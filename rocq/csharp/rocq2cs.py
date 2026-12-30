#!/usr/bin/env python3
"""Translate a Rocq JSON extraction to C#.

    rocq2cs.py [--state TYPE]... obj3_core.json NAMESPACE CLASS ROOT... > Core.cs

Three passes over the extracted declarations:

1. keep what the roots reach;
2. infer the type of every expression (the JSON gives types only for
   top-level definitions, but C# needs them on locals and generic calls);
3. print C#.  Inductive types become sealed classes, enums or, for the types
   that ExtractCSharp.v maps, long, BigInteger, char and string.  Matches in
   tail position become if/switch statements.  A definition of n arguments
   becomes a method of n parameters, and a self tail call becomes a loop,
   because C# compilers do not eliminate tail calls.

The program is pure and strict, so the order in which arguments and local
definitions are evaluated does not matter; branches that Rocq does not take
are never evaluated.
"""
import json, re, sys, threading
from collections import Counter

# ---------------------------------------------------------------- types
class Meta:
    __slots__ = ("ref",)
    def __init__(self): self.ref = None

# A type is a Meta, ("var", name) or (constructor, [args]); "->" is a constructor.
def con(name, *args): return (name, list(args))
def arrow(a, b): return ("->", [a, b])
BOOL, LONG, BIG, CHAR, STRING, UNIT = map(con, ("bool", "long", "BigInteger", "char", "string", "unit"))

def prune(t):
    while isinstance(t, Meta) and t.ref is not None: t = t.ref
    return t

class TypeError_(Exception): pass

def occurs(m, t):
    t = prune(t)
    if t is m: return True
    return not isinstance(t, Meta) and t[0] != "var" and any(occurs(m, a) for a in t[1])

def unify(a, b):
    a, b = prune(a), prune(b)
    if a is b: return
    if isinstance(a, Meta):
        if occurs(a, b): raise TypeError_("infinite type")
        a.ref = b
    elif isinstance(b, Meta): unify(b, a)
    elif a[0] != b[0] or a[0] == "var" and a[1] != b[1] or len(a[1]) != len(b[1]):
        raise TypeError_(f"{a} is not {b}")
    elif a[0] != "var":
        for x, y in zip(a[1], b[1]): unify(x, y)

def subst(t, env):
    t = prune(t)
    if isinstance(t, Meta): return t
    if t[0] == "var": return env.get(t[1], t)
    return (t[0], [subst(a, env) for a in t[1]])

def type_vars(t, acc):
    t = prune(t)
    if isinstance(t, Meta): return acc
    if t[0] == "var":
        if t[1] not in acc: acc.append(t[1])
    else:
        for a in t[1]: type_vars(a, acc)
    return acc

def split(t, n):
    args = []
    for _ in range(n):
        t = prune(t)
        assert t[0] == "->", t
        args.append(t[1][0]); t = t[1][1]
    return args, prune(t)

# ---------------------------------------------------------------- names
KEYWORDS = set("""abstract as base bool break byte case catch char checked class const continue decimal
default delegate do double else enum event explicit extern false finally fixed float for foreach goto if
implicit in int interface internal is lock long namespace new null object operator out override params
private protected public readonly ref return sbyte sealed short sizeof stackalloc static string struct
switch this throw true try typeof uint ulong unchecked unsafe ushort using var virtual void volatile
while""".split())

def ident(s):
    s = re.sub(r"\W", "_", s.replace("'", "_p"))
    return "@" + s if s in KEYWORDS else s
def pascal(s):
    s = ident(s).lstrip("@")
    return "".join(p[:1].upper() + p[1:] for p in s.split("_") if p) or "Item"

class Var:
    """A local variable.  [arity] is set for local functions, with their
    parameters in [params]; [takes] is how many arguments at a time the
    delegate in a function parameter takes."""
    def __init__(self, name, ty):
        self.name, self.ty, self.arity, self.uses, self.cs, self.tvars = name, ty, None, 0, None, []
        self.params, self.takes = None, 1

class Ctor:
    def __init__(self, ind, name, args): self.ind, self.name, self.args, self.fields = ind, name, args, []

class Ind:
    def __init__(self, name, params): self.name, self.params, self.ctors = name, params, []
    @property
    def is_enum(self): return self.name not in BUILTIN and not self.params and len(self.ctors) > 1 and all(not c.args for c in self.ctors)

BUILTIN = {"long", "BigInteger", "char", "string", "bool"}

STATES = set()  # types whose functions take the state directly (--state)

def push_args(e, args):
    """[e] applied to variables, with the application moved to where a function appears."""
    if not args: return e
    w = e["what"]
    if w == "expr:case":
        return {**e, "cases": [{**c, "body": push_args(c["body"], args)} for c in e["cases"]]}
    if w == "expr:let": return {**e, "body": push_args(e["body"], args)}
    if w == "expr:apply": return {**e, "args": e["args"] + args}
    if w == "expr:exception": return e
    if w == "expr:lambda" and e["argnames"]:
        n = min(len(args), len(e["argnames"]))
        rest = e["argnames"][n:]
        body = {**e, "argnames": rest} if rest else e["body"]
        body = push_args(body, args[n:])
        for x, a in reversed(list(zip(e["argnames"], args))):
            body = {"what": "expr:let", "name": x, "nameval": a, "body": body}
        return body
    return {"what": "expr:apply", "func": e, "args": args}

# ---------------------------------------------------------------- inlining
class Inline:
    """Inline the small functions of the state monads (bind, return, get...),
    when they are applied to a state.  Without this a monadic fold is a chain
    of closures that call each other last; with it, it is a loop."""
    MAX = 40
    def __init__(self, prog): self.p, self.defs, self.n = prog, {}, 0

    def fresh(self, name):  # no name of the source has a digit after "'"
        self.n += 1
        return f"{re.sub(r"'\d+$", '', name)}'{self.n}"

    @staticmethod
    def size(x):
        if isinstance(x, list): return sum(map(Inline.size, x))
        return ("what" in x) + sum(map(Inline.size, x.values())) if isinstance(x, dict) else 0

    def consider(self, d):
        """Remember a definition that is worth inlining."""
        args, _ = split(d["ty"], d["params"])
        if args and prune(args[-1])[0] in STATES and self.size(d["value"]) <= self.MAX: self.defs[d["name"]] = d

    def run(self, x):
        if isinstance(x, list): return [self.run(y) for y in x]
        if not isinstance(x, dict): return x
        if x.get("what") == "expr:apply" and x["func"]["what"] == "expr:global":
            d = self.defs.get(x["func"]["name"])
            if d and len(x["args"]) >= d["params"]: return self.run(self.instance(d, x["args"]))
        x = {k: self.run(v) for k, v in x.items()}
        if x.get("what") == "expr:case" and x["expr"]["what"] == "expr:constructor":
            for c in x["cases"]:  # the constructor is known
                p = c["pat"]
                if p["what"] != "pat:constructor" or any(isinstance(a, dict) for a in p["argnames"]): break
                if p["name"] == x["expr"]["name"]:
                    ys = {a: self.fresh(a) for a in p["argnames"]}
                    return self.lets([(ys[a], v) for a, v in zip(p["argnames"], x["expr"]["args"]) if a != "_"],
                                     self.rename(c["body"], ys))
        return x

    @staticmethod
    def lets(bs, body):
        for y, v in reversed(bs): body = {"what": "expr:let", "name": y, "nameval": v, "body": body}
        return body

    def instance(self, d, args):
        """The body of [d] applied to [args].  Its binders get new names and
        the arguments are named first, so no variable is captured.  A function
        that is called in one place is moved there."""
        lam, env, bs = d["value"], {}, []
        for x, a in zip(lam["argnames"], args):
            if self.called_once(lam["body"], x): env[x] = a
            else:
                y = self.fresh(x); env[x] = y; bs.append((y, a))
        rest = []
        for a in args[d["params"]:]:
            y = self.fresh("x"); bs.append((y, a)); rest.append({"what": "expr:rel", "name": y})
        return self.lets(bs, push_args(self.rename(lam["body"], env), rest))

    def called_once(self, body, x):
        heads = uses = 0
        def walk(e, under):
            nonlocal heads, uses
            if isinstance(e, list):
                for y in e: walk(y, under)
            elif isinstance(e, dict):
                if e.get("what") == "expr:rel" and e["name"] == x: uses += 1
                if e.get("what") == "expr:apply" and not under and e["func"].get("name") == x and e["func"]["what"] == "expr:rel": heads += 1
                under = under or e.get("what") in ("expr:lambda", "expr:fix")
                for y in e.values(): walk(y, under)
        walk(body, False)
        return heads == uses == 1

    def rename(self, e, env):
        """Substitute variables by names or expressions and rename all binders."""
        if isinstance(e, list): return [self.rename(y, env) for y in e]
        if not isinstance(e, dict): return e
        w = e.get("what")
        def bound(names):
            ys = [n if n == "_" else self.fresh(n) for n in names]
            return ys, {**env, **dict(zip(names, ys))}
        if w == "expr:rel":
            v = env.get(e["name"], e["name"])
            return v if isinstance(v, dict) else {**e, "name": v}
        if w == "expr:apply":
            f, args = self.rename(e["func"], env), self.rename(e["args"], env)
            if f["what"] in ("expr:rel", "expr:global"): return {**e, "func": f, "args": args}
            bs = []
            for i, a in enumerate(args):
                if a["what"] != "expr:rel" or not re.search(r"'\d+$", a["name"]):
                    y = self.fresh("x"); bs.append((y, a)); args[i] = {"what": "expr:rel", "name": y}
            return self.lets(bs, push_args(f, args))
        if w == "expr:lambda":
            ys, env2 = bound(e["argnames"])
            return {**e, "argnames": ys, "body": self.rename(e["body"], env2)}
        if w == "expr:let":
            (y,), env2 = bound([e["name"]])
            return {**e, "name": y, "nameval": self.rename(e["nameval"], env), "body": self.rename(e["body"], env2)}
        if w == "expr:fix":
            ys, env2 = bound([f["name"] for f in e["funcs"]])
            return {**e, "funcs": [{**f, "name": y, "body": self.rename(f["body"], env2)} for f, y in zip(e["funcs"], ys)]}
        if w == "case":
            p = e["pat"]
            if p["what"] == "pat:rel":
                (y,), env2 = bound([p["name"]]); p = {**p, "name": y}
            elif p["what"] == "pat:constructor":
                ys, env2 = bound([a.get("name", "_") if isinstance(a, dict) else a for a in p["argnames"]])
                p = {**p, "argnames": ys}
            else: env2 = env
            return {**e, "pat": p, "body": self.rename(e["body"], env2)}
        return {k: self.rename(v, env) for k, v in e.items()}

# ---------------------------------------------------------------- program
class Program:
    def __init__(self, decls, roots):
        self.aliases, self.inds, self.ctors = {}, {}, {}
        self.terms, self.order, self.inline = {}, [], Inline(self)
        for d in decls:
            if d["what"] == "decl:type": self.aliases[d["name"]] = d
            elif d["what"] == "decl:ind" and [len(c["argtypes"]) for c in d["constructors"]] == [1]:
                # extraction erases a constructor that wraps a single value
                self.aliases[d["name"]] = {**d, "value": d["constructors"][0]["argtypes"][0]}
        for d in decls:
            if d["what"] == "decl:ind":
                if d["name"] not in self.aliases: self.add_ind(d)
            elif d["what"] == "decl:term":
                self.add_term(d)
                if not d["custom"]: self.inline.consider(d)
            elif d["what"] == "decl:fixgroup":
                for f in d["fixlist"]: self.add_term(f)
        for d in self.terms.values():
            if not d["custom"]: d["value"] = self.inline.run(d["value"])
        self.reach(roots)
        self.name_fields()

    def ty(self, j, params=()):
        w = j["what"]
        if w == "type:arrow": return arrow(self.ty(j["left"], params), self.ty(j["right"], params))
        if w == "type:var": return ("var", j["name"])
        if w == "type:varidx": return ("var", "T%s" % j["name"])
        if w == "type:glob":
            args = [self.ty(a, params) for a in j["args"]]
            d = self.aliases.get(j["name"])
            if d: return subst(self.ty(d["value"]), dict(zip(d["argnames"], args)))
            return (j["name"], args)
        return UNIT  # dummy: a proof or a type

    def add_ind(self, d):
        ind = self.inds.setdefault(d["name"], Ind(d["name"], d["argnames"]))
        for c in d["constructors"]:
            k = Ctor(ind, c["name"], [self.ty(a) for a in c["argtypes"]])
            ind.ctors.append(k); self.ctors[k.name] = k

    def add_term(self, d):
        if d["name"] in self.terms: return
        t = self.ty(d["type"])
        d["tvars"], d["ty"] = type_vars(t, []), t
        d["tvars"].sort(key=lambda v: int(v[1:]))
        d["params"] = len(d["value"]["argnames"])
        d["custom"] = d["name"].startswith("Rt.")
        if d["custom"]:  # methods of the runtime take all their arguments
            n, u = 0, prune(t)
            while u[0] == "->": n += 1; u = prune(u[1][1])
            d["params"] = n
        else: self.raise_arity(d)
        self.terms[d["name"]] = d; self.order.append(d["name"])

    def raise_arity(self, d):
        """Let functions into a state monad, and other names for functions, take
        the remaining arguments directly instead of returning a closure."""
        lam = d["value"]; body = lam["body"]
        _, res = split(d["ty"], d["params"])
        n = 0
        f = body["func"] if body["what"] == "expr:apply" else body
        args = body["args"] if body["what"] == "expr:apply" else []
        if not d["params"] and f["what"] == "expr:global" and all(a["what"] == "expr:global" or a["what"] == "expr:constructor" and not a["args"] for a in args):
            n = max(0, self.terms[f["name"]]["params"] - len(args))
        else:
            t = res
            while t[0] == "->" and prune(t[1][0])[0] in STATES: n += 1; t = prune(t[1][1])
        if not n: return
        names = [f"{x}'eta" for x in ("s", "io", "x", "y", "z", "u", "v", "w")][:n] if n and prune(res)[0] == "->" and prune(res[1][0])[0] in STATES else [f"x{i+1}" for i in range(n)]
        d["params"] += n
        d["value"] = {**lam, "argnames": lam["argnames"] + names,
                      "body": push_args(body, [{"what": "expr:rel", "name": x} for x in names])}

    def reach(self, roots):
        seen, todo = set(), list(roots)
        def globals_(x):
            if isinstance(x, dict):
                if x.get("what") == "expr:global": todo.append(x["name"])
                for v in x.values(): globals_(v)
            elif isinstance(x, list):
                for v in x: globals_(v)
        while todo:
            n = todo.pop()
            if n in seen: continue
            seen.add(n)
            if not self.terms[n]["custom"]: globals_(self.terms[n]["value"])
        self.order = [n for n in self.order if n in seen and not self.terms[n]["custom"]]

    def name_fields(self):
        """Name constructor fields after the variables that matches bind to them."""
        seen = {}
        def walk(x):
            if isinstance(x, dict):
                if x.get("what") == "pat:constructor":
                    for i, a in enumerate(x["argnames"]):
                        if isinstance(a, dict): a = a.get("name", "_")
                        a = pascal(re.sub(r"\d*('\d+)?$", "", a))
                        if a != "Item": seen.setdefault((x["name"], i), Counter())[a] += 1
                for v in x.values(): walk(v)
            elif isinstance(x, list):
                for v in x: walk(v)
        for n in self.order: walk(self.terms[n]["value"])
        fixed = {"Cons": ["Head", "Tail"], "Some": ["Value"], "Pair": ["Fst", "Snd"], "Inl": ["Value"], "Inr": ["Value"]}
        for c in self.ctors.values():
            taken = {self.type_name(c.ind.name), self.ctor_name(c), "I", *c.ind.params}
            for i in range(len(c.args)):
                best = seen.get((c.name, i))
                f = fixed[c.name][i] if c.name in fixed else best.most_common(1)[0][0] if best else f"Item{i+1}"
                while f in taken: f = f + "_" if not f[-1].isdigit() else f + "a"
                taken.add(f); c.fields.append(f)

    # -------------------------------------------------- C# spelling of types
    def type_name(self, n):
        if n in BUILTIN: return n
        return pascal(n) + ("_" if n.endswith("_") else "")
    def ctor_name(self, c):
        if len(c.ind.ctors) == 1: return self.type_name(c.ind.name)
        n = ident(c.name)
        return n + "_" if any(self.type_name(i) == n for i in self.inds) else n
    def cs(self, t):
        t = prune(t)
        if isinstance(t, Meta): return "Unit"  # nothing depends on it
        if t[0] == "var": return t[1]
        if t[0] == "->": return f"Func<{self.cs(t[1][0])}, {self.cs(t[1][1])}>"
        return self.type_name(t[0]) + self.targs(t[1])
    def cs_as(self, t, takes):
        """The type of a delegate that takes several arguments at once."""
        if takes == 1: return self.cs(t)
        args, res = split(t, takes)
        return f"Func<{', '.join(map(self.cs, args + [res]))}>"
    def targs(self, ts): return "<" + ", ".join(map(self.cs, ts)) + ">" if ts else ""

# ---------------------------------------------------------------- inference
class Infer:
    def __init__(self, prog): self.p = prog

    def decl(self, d):
        self.name = d["name"]
        self.check(d["value"], {}, d["ty"])

    def check(self, e, env, want):
        got = self.expr(e, env)
        try: unify(got, want)
        except TypeError_ as x: raise SystemExit(f"{self.name}: {e['what']}: {x}")

    def expr(self, e, env):
        e["ty"] = t = getattr(self, "e_" + e["what"][5:])(e, env)
        return t

    def bind(self, name, ty): return Var(name, ty)

    def e_rel(self, e, env):
        v = e["var"] = env[e["name"]]
        v.uses += 1
        if not v.tvars: return v.ty
        e["targs"] = [Meta() for _ in v.tvars]
        return self.replace_metas(v.ty, dict(zip(map(id, v.tvars), e["targs"])))

    def replace_metas(self, t, m):
        t = prune(t)
        if isinstance(t, Meta): return m.get(id(t), t)
        return t if t[0] == "var" else (t[0], [self.replace_metas(a, m) for a in t[1]])

    def e_global(self, e, env):
        d = self.p.terms[e["name"]]
        e["targs"] = [Meta() for _ in d["tvars"]]
        return subst(d["ty"], dict(zip(d["tvars"], e["targs"])))

    def e_lambda(self, e, env):
        env = dict(env); e["vars"] = []
        for n in e["argnames"]:
            v = self.bind(n, Meta()); e["vars"].append(v); env[n] = v
        t = self.expr(e["body"], env)
        for v in reversed(e["vars"]): t = arrow(v.ty, t)
        return t

    def e_apply(self, e, env):
        f = self.expr(e["func"], env)
        for a in e["args"]:
            f = prune(f)
            if isinstance(f, Meta): unify(f, arrow(Meta(), Meta())); f = prune(f)
            self.check(a, env, f[1][0]); f = f[1][1]
        return f

    def e_constructor(self, e, env):
        c = self.p.ctors[e["name"]]
        ts = [Meta() for _ in c.ind.params]
        m = dict(zip(c.ind.params, ts))
        for a, t in zip(e["args"], c.args): self.check(a, env, subst(t, m))
        return (c.ind.name, ts)

    def e_let(self, e, env):
        w = e["nameval"]
        if w["what"] == "expr:rel" and env[w["name"]].arity is None:  # another name
            e["var"] = None
            return self.expr(e["body"], {**env, e["name"]: env[w["name"]]})
        t = self.expr(e["nameval"], env)
        v = e["var"] = self.bind(e["name"], t)
        if e["nameval"]["what"] == "expr:lambda": self.local_function(v, e["nameval"], env)
        return self.expr(e["body"], {**env, e["name"]: v})

    def local_function(self, v, lam, env):
        """A local function; types that nothing else fixes are its parameters."""
        v.arity, v.params = len(lam["argnames"]), lam["vars"]
        fixed = set()
        def metas(t, f):
            t = prune(t)
            if isinstance(t, Meta): f(t)
            elif t[0] != "var":
                for a in t[1]: metas(a, f)
        for w in env.values():
            if not w.tvars: metas(w.ty, lambda m: fixed.add(id(m)))
        def generalize(m):
            if id(m) not in fixed and m not in v.tvars: v.tvars.append(m)
        metas(v.ty, generalize)

    def e_fix(self, e, env):
        vs = [self.bind(f["name"], Meta()) for f in e["funcs"]]
        env2 = {**env, **{v.name: v for v in vs}}
        for v, f in zip(vs, e["funcs"]):
            self.check(f["body"], env2, v.ty)
            v.arity, v.params = len(f["body"]["argnames"]), f["body"]["vars"]
        e["vars"] = vs
        return vs[e["for"]].ty

    def e_case(self, e, env):
        s = self.expr(e["expr"], env)
        out = Meta()
        for c in e["cases"]:
            p, env2, w = c["pat"], env, c["pat"]["what"]
            if w == "pat:rel":
                p["var"] = self.bind(p["name"], s); env2 = {**env, p["name"]: p["var"]}
            elif w == "pat:constructor":
                k = p["ctor"] = self.p.ctors[p["name"]]
                ts = [Meta() for _ in k.ind.params]; m = dict(zip(k.ind.params, ts))
                unify(s, (k.ind.name, ts))
                p["vars"], env2 = [], dict(env)
                for a, t in zip(p["argnames"], k.args):
                    if isinstance(a, dict):
                        assert a["what"] in ("pat:rel", "pat:wild"), a
                        a = a.get("name", "_")
                    v = self.bind(a, subst(t, m)); p["vars"].append(v); env2[a] = v
            else: assert w == "pat:wild", w
            self.check(c["body"], env2, out)
        return out

    def e_dummy(self, e, env): return UNIT
    def e_exception(self, e, env): return Meta()
    def e_axiom(self, e, env): return Meta()

# ---------------------------------------------------------------- delegates
def callee(prog, f):
    """The parameters of a function called by name, or None."""
    if f["what"] == "expr:global":
        d = prog.terms[f["name"]]
        return None if d["custom"] else d["value"]["vars"]
    return f["var"].params if f["what"] == "expr:rel" else None

def uncurry(prog):
    """Find the function parameters that are always applied to several
    arguments at once: they become delegates of that many parameters, which
    saves a closure per argument.  Other values stay curried."""
    direct, passed, params = {}, {}, []
    def function(vs):
        for v in vs:
            n, t = 0, prune(v.ty)
            while not isinstance(t, Meta) and t[0] == "->": n += 1; t = prune(t[1][1])
            if n > 1: params.append((v, n))
    def walk(x):
        if isinstance(x, list):
            for y in x: walk(y)
        if not isinstance(x, dict): return
        w = x.get("what")
        if w == "expr:apply":
            f = x["func"]
            if f["what"] == "expr:rel": direct[f["var"]] = min(len(x["args"]), direct.get(f["var"], 99))
            for a, p in zip(x["args"], callee(prog, f) or []):
                if a["what"] == "expr:rel": passed.setdefault(a["var"], []).append(p)
        elif w == "expr:let" and x["var"] and x["var"].params: function(x["var"].params)
        elif w == "expr:fix":
            for v in x["vars"]: function(v.params)
        for k in ("body", "value", "args", "func", "expr", "cases", "nameval", "funcs"):
            if k in x: walk(x[k])
    for n in prog.order:
        function(prog.terms[n]["value"]["vars"]); walk(prog.terms[n]["value"])
    known = {v for v, _ in params}
    for v, n in params: v.takes = min(n, direct.get(v, 99)) if v in direct or passed.get(v) else 1
    changed = True
    while changed:
        changed = False
        for v, _ in params:
            n = min([v.takes] + [p.takes if p in known else 1 for p in passed.get(v, [])]) if v not in direct else v.takes
            if n != v.takes: v.takes, changed = n, True

# ---------------------------------------------------------------- printing
class Loop:
    """The function being printed, for its self tail calls."""
    def __init__(self, key, params): self.key, self.params = key, params

RETURN = None  # destination of a statement: return, or the name of a variable

class Emit:
    def __init__(self, prog): self.p, self.out, self.depth = prog, [], 0

    # ---- output
    def line(self, s): self.out.append("    " * self.depth + s)
    def capture(self, f):
        saved, self.out = self.out, []
        r = f(); body, self.out = self.out, saved
        return r, body
    def block(self, f, head=None, tail="}"):
        if head: self.line(head)
        self.line("{"); self.depth += 1
        f()
        self.depth -= 1; self.line(tail)

    def fresh(self, name):
        n = ident(re.sub(r"'(\d+|eta)$", "", name).strip("_") or "x")
        if n not in self.names: self.names[n] = 0; return n
        while True:
            self.names[n] += 1
            m = f"{n.lstrip('@')}_{self.names[n]}"
            if m not in self.names: self.names[m] = 0; return m
    def declare(self, v): v.cs = self.fresh(v.name); return v.cs

    # ---- constants
    def constant(self, e):
        """The value of a closed numeral, character or string, or None."""
        if e["what"] != "expr:constructor": return None
        if "const" in e: return e["const"]
        e["const"] = r = self.constant_(e)
        return r
    def constant_(self, e):
        n, args = e["name"], e["args"]
        if n == "str:Cons":  # long: no recursion
            s = ""
            while e["name"] == "str:Cons":
                c = self.constant(e["args"][0])
                if c is None or e["args"][1]["what"] != "expr:constructor": return None
                s += c; e = e["args"][1]
            return s
        if n == "str:Empty": return ""
        if n in ("True", "False"): return n == "True"
        if ":" not in n: return None
        xs = [self.constant(a) for a in args]
        if None in xs: return None
        if n == "ascii:Ascii": return chr(sum(1 << i for i, b in enumerate(xs) if b))
        return {"nat:O": lambda: 0, "nat:S": lambda: xs[0] + 1, "pos:H": lambda: 1, "pos:O": lambda: 2 * xs[0],
                "pos:I": lambda: 2 * xs[0] + 1, "N:0": lambda: 0, "Z:0": lambda: 0, "N:pos": lambda: xs[0],
                "Z:pos": lambda: xs[0], "Z:neg": lambda: -xs[0]}[n]()
    def literal(self, x, ty):
        if isinstance(x, bool): return "true" if x else "false"
        if ty == "char": return "'" + self.escape(x, "'") + "'"
        if ty == "string": return '"' + self.escape(x, '"') + '"'
        if ty == "long": return f"{x}L"
        if x in (0, 1): return ("BigInteger.Zero", "BigInteger.One")[x]
        if abs(x) >= 1 << 63: return f'BigInteger.Parse("{x}")'
        return f"new BigInteger({x})"
    def escape(self, s, q):
        named = {"\n": "\\n", "\t": "\\t", "\r": "\\r", "\\": "\\\\", q: "\\" + q}
        return "".join(named.get(c) or (c if " " <= c <= "~" else f"\\u{ord(c):04x}") for c in s)

    # ---- expressions: print the statements needed first, return the C# text
    def val(self, e): return getattr(self, "v_" + e["what"][5:])(e)

    def v_rel(self, e):
        v = e["var"]
        if v.arity is None: return self.adapt(v.cs, v.takes, 1)
        return self.eta(v.cs + self.p.targs(e.get("targs", [])), v.params, v.arity)

    def adapt(self, f, have, want):
        """Regroup the arguments of a delegate."""
        if have == want: return f
        n = max(have, want)
        xs = [self.fresh("a") for _ in range(n)]
        calls = f"({', '.join(xs[:have])})" + "".join(f"({x})" for x in xs[have:])
        return self.params(xs, want) + f + calls

    def params(self, xs, takes):
        """The head of a lambda that takes its first arguments together."""
        first, rest = xs[:takes], xs[takes:]
        return (first[0] if len(first) == 1 else f"({', '.join(first)})") + " => " + "".join(f"{x} => " for x in rest)

    def val_as(self, e, takes):
        """A function value as a delegate of [takes] parameters."""
        if takes == 1: return self.val(e)
        w = e["what"]
        if w == "expr:rel":
            v = e["var"]
            if v.arity is None: return self.adapt(v.cs, v.takes, takes)
            return self.eta(v.cs + self.p.targs(e.get("targs", [])), v.params, v.arity, takes)
        if w == "expr:global" and self.p.terms[e["name"]]["params"]:
            return self.eta(self.fname(e["name"]) + self.p.targs(e["targs"]), callee(self.p, e), self.p.terms[e["name"]]["params"], takes)
        if w == "expr:lambda" and len(e["argnames"]) >= takes: return self.closure(e["vars"], e["body"], takes)
        if w == "expr:apply":
            f = e["func"]
            n = self.p.terms[f["name"]]["params"] if f["what"] == "expr:global" else f["var"].arity if f["what"] == "expr:rel" else 0
            if n and n - len(e["args"]) >= takes: return self.v_apply(e, takes)
        return self.adapt(self.simple(self.val(e), e["ty"]), 1, takes)

    def args(self, args, ps):
        return [self.val_as(a, p.takes) if p else self.val(a) for a, p in zip(args, list(ps or []) + [None] * len(args))]

    def v_global(self, e):
        d = self.p.terms[e["name"]]
        f = self.fname(e["name"]) + self.p.targs(e["targs"])
        if d["params"] == 0: return f + "()" if d["tvars"] else f
        return self.eta(f, callee(self.p, e), d["params"])

    def fname(self, n): return n if n.startswith("Rt.") else ident(n)

    def eta(self, f, ps, n, takes=1):
        """A method of n parameters as a delegate."""
        ps = list(ps or [])
        if n == takes and all(p.takes == 1 for p in ps): return f
        k = max(n, takes)
        xs = [self.fresh("a") for _ in range(k)]
        ys = [self.adapt(x, 1, p.takes) for x, p in zip(xs, ps)] + xs[len(ps):n]
        return self.params(xs, takes) + f"{f}({', '.join(ys)})" + "".join(f"({x})" for x in xs[n:])

    def v_dummy(self, e): return "default(Unit)"
    def v_exception(self, e): return f"Rt.Absurd<{self.p.cs(e['ty'])}>()"
    v_axiom = v_exception

    def v_constructor(self, e):
        c, k = self.p.ctors[e["name"]], self.constant(e)
        if k is not None: return self.literal(k, c.ind.name)
        if c.name == "nat:S":
            n = 0
            while e["what"] == "expr:constructor" and e["name"] == "nat:S": n += 1; e = e["args"][0]
            return f"({self.val(e)} + {n})"
        if c.name in ("N:pos", "Z:pos"): return self.val(e["args"][0])
        args = [self.val(a) for a in e["args"]]
        if c.name == "Z:neg": return f"(-{args[0]})"
        if c.name == "pos:O": return f"({args[0]} * 2)"
        if c.name == "pos:I": return f"({args[0]} * 2 + 1)"
        if c.name == "str:Cons": return f"({args[0]}.ToString() + {args[1]})"
        if c.name == "ascii:Ascii": return f"Rt.CharOfBits({', '.join(args)})"
        t = self.p.ctor_name(c)
        if c.ind.is_enum: return f"{self.p.type_name(c.ind.name)}.{t}"
        t += self.p.targs(prune(e["ty"])[1])
        return f"new {t}({', '.join(args)})" if args else f"{t}.I"

    def v_lambda(self, e):
        if not e["argnames"]: return self.val(e["body"])
        return self.closure(e["vars"], e["body"])

    def closure(self, vs, body, takes=1):
        head = self.params([self.declare(v) for v in vs], takes)
        loop, self.loop = self.loop, None
        self.depth += 1
        _, out = self.capture(lambda: self.stmt(body, RETURN))
        self.depth -= 1
        self.loop = loop
        if len(out) == 1 and out[0].lstrip().startswith("return "): return head + out[0].lstrip()[7:-1]
        return head + "{\n" + "\n".join(out) + "\n" + "    " * self.depth + "}"

    def v_apply(self, e, takes=1):
        f, args = e["func"], e["args"]
        n = None
        if f["what"] == "expr:global":
            d = self.p.terms[f["name"]]
            if d["params"]: n, head = d["params"], self.fname(f["name"]) + self.p.targs(f["targs"])
        elif f["what"] == "expr:rel" and f["var"].arity is not None:
            n, head = f["var"].arity, f["var"].cs + self.p.targs(f.get("targs", []))
        if n is None:
            if f["what"] == "expr:rel" and f["var"].takes > 1:
                k = f["var"].takes
                return f"{f['var'].cs}({', '.join(self.val(a) for a in args[:k])})" + "".join(f"({self.val(a)})" for a in args[k:])
            head = self.simple(self.val(f), f["ty"])
            return head + "".join(f"({self.val(a)})" for a in args)
        if len(args) < n:  # evaluate the arguments now, as OCaml does
            ps = list(callee(self.p, f) or [])
            xs = [self.simple(x, a["ty"], p.takes if p else 1)
                  for x, a, p in zip(self.args(args, ps), args, ps + [None] * n)]
            ys = [self.fresh("a") for _ in range(n - len(args))]
            zs = [self.adapt(y, 1, p.takes) for y, p in zip(ys, ps[len(args):])] if ps else ys
            return self.params(ys, takes) + f"{head}({', '.join(xs + zs)})"
        if head == "Rt.PhysEq": head = "ReferenceEquals"
        xs = self.args(args[:n], callee(self.p, f)) + [self.val(a) for a in args[n:]]
        return f"{head}({', '.join(xs[:n])})" + "".join(f"({x})" for x in xs[n:])

    def simple(self, s, ty, takes=1):
        """Give a name to a value unless it is one."""
        if re.fullmatch(r"@?\w+(\.\w+)*|\w+(<[\w<>, ]*>)?\.I|-?\d+L|'.'", s) and s != "default": return s
        x = self.fresh("t")
        self.line(f"{self.p.cs_as(ty, takes)} {x} = {s};")
        return x

    def v_let(self, e):
        self.let(e)
        return self.val(e["body"])

    def let(self, e):
        v = e["var"]
        if v is None or v.uses == 0: return
        if v.arity is not None: self.function([v], [e["nameval"]]); return
        w = e["nameval"]
        if w["what"] == "expr:case" and len(w["cases"]) > 1 and not self.is_boolean_op(w):
            x = self.declare(v)
            self.line(f"{self.p.cs(v.ty)} {x};")
            self.stmt(w, x)
        else:
            s = self.val(w)
            self.line(f"{self.p.cs(v.ty)} {self.declare(v)} = {s};")

    def v_fix(self, e):
        self.function(e["vars"], [f["body"] for f in e["funcs"]])
        v = e["vars"][e["for"]]
        return self.eta(v.cs, v.params, v.arity)

    def function(self, vs, lams):
        """Local functions."""
        for v in vs: self.declare(v)
        for v, lam in zip(vs, lams):
            names = {}
            for i, m in enumerate(v.tvars):
                m.ref = ("var", f"{pascal(v.cs)}{i+1}"); names[i] = m.ref[1]
            tv = "<" + ", ".join(names.values()) + ">" if names else ""
            args, res = split(v.ty, v.arity)
            self.body(f"{self.p.cs(res)} {v.cs}{tv}", v, lam)

    def body(self, head, key, lam):
        """A method or local function: parameters, then a loop if it calls itself last."""
        ps = [self.fresh(v.name) for v in lam["vars"]]
        saved, self.loop = self.loop, Loop(key, ps)
        loops = self.tail_calls(lam["body"])
        # closures must not see the parameters change: give each round its own copies
        copies = loops and self.makes_closures(lam["body"])
        for v, p in zip(lam["vars"], ps): v.cs = p + "_v" if copies and v.uses else p
        sig = f"{head}({', '.join(f'{self.p.cs_as(v.ty, v.takes)} {p}' for v, p in zip(lam['vars'], ps))})"
        def round_():
            if copies:
                for v, p in zip(lam["vars"], ps):
                    if v.uses: self.line(f"{self.p.cs_as(v.ty, v.takes)} {p}_v = {p};")
            self.stmt(lam["body"], RETURN)
        if loops: self.block(lambda: self.block(round_, "while (true)"), sig)
        else:
            self.depth += 1
            _, out = self.capture(round_)
            self.depth -= 1
            if len(out) == 1 and out[0].lstrip().startswith("return "): self.line(f"{sig} => {out[0].lstrip()[7:]}")
            else: self.line(sig); self.line("{"); self.out += out; self.line("}")
        self.loop = saved

    def makes_closures(self, x):
        if isinstance(x, list): return any(map(self.makes_closures, x))
        if not isinstance(x, dict): return False
        if x.get("what") == "expr:lambda" and x["argnames"] or x.get("what") == "expr:fix": return True
        if x.get("what") == "expr:apply":
            f = x["func"]
            n = self.p.terms[f["name"]]["params"] if f["what"] == "expr:global" else f["var"].arity if f["what"] == "expr:rel" else 0
            if n and n > len(x["args"]): return True
        return any(self.makes_closures(v) for k, v in x.items() if k in ("body", "value", "args", "func", "expr", "cases", "nameval"))

    def is_boolean_op(self, e): return e["what"] == "expr:case" and self.boolean(e) is not None

    def boolean(self, e):
        """Recognize a && b, a || b and !a."""
        cs = {c["pat"]["name"]: c["body"] for c in e["cases"] if c["pat"]["what"] == "pat:constructor"}
        if set(cs) != {"True", "False"}: return None
        t, f = self.constant(cs["True"]), self.constant(cs["False"])
        t = t if isinstance(t, bool) else None; f = f if isinstance(f, bool) else None
        if t is False and f is True: return "!", None
        if t is True and f is False: return "", None
        if f is False: return "&&", cs["True"]
        if t is True: return "||", cs["False"]
        return None

    def v_case(self, e):
        op = self.boolean(e)
        if op:
            a = self.val(e["expr"])
            if op[1] is None: return op[0] + self.paren(a)
            self.depth += 1
            names = dict(self.names)
            b, pre = self.capture(lambda: self.val(op[1]))
            self.depth -= 1
            if not pre: return f"{self.paren(a, op[0])} {op[0]} {self.paren(b, op[0])}"
            self.names = names
            x = self.fresh("b")
            self.line(f"bool {x} = {a};")
            self.block(lambda: self.line(f"{x} = {self.val(op[1])};"), f"if ({'' if op[0] == '&&' else '!'}{x})")
            return x
        if len(e["cases"]) == 1:
            self.open_single(e)
            return self.val(e["cases"][0]["body"])
        x = self.fresh("r")
        self.line(f"{self.p.cs(e['ty'])} {x};")
        self.stmt(e, x)
        return x

    def paren(self, s, op=None):
        depth = 0; quoted = None; i = 0
        ops = set()
        while i < len(s):  # operators outside brackets and quotes
            c = s[i]
            if quoted:
                if c == "\\": i += 1
                elif c == quoted: quoted = None
            elif c in "\"'": quoted = c
            elif c in "([{": depth += 1
            elif c in ")]}": depth -= 1
            elif depth == 0 and s[i:i+2] in ("&&", "||"): ops.add(s[i:i+2])
            i += 1
        return s if not ops or ops == {op} else f"({s})"

    # ---- statements
    def stmt(self, e, dest):
        w = e["what"]
        if w == "expr:let":
            self.let(e); self.stmt(e["body"], dest)
        elif w == "expr:case" and not self.is_boolean_op(e): self.case(e, dest)
        elif w == "expr:case" and dest is RETURN and self.loop and self.tail_calls(e): self.case(e, dest)
        elif w == "expr:lambda" and not e["argnames"]: self.stmt(e["body"], dest)
        elif w == "expr:apply" and dest is RETURN and self.self_call(e):
            ps = self.loop.params
            new = list(zip(ps, self.args(e["args"], callee(self.p, e["func"]))))
            new = [(p, a) for p, a in new if a not in (p, p + "_v")]
            if len(new) == 1: self.line(f"{new[0][0]} = {new[0][1]};")
            else:
                # assign directly when no later value reads the parameter
                text = [a for _, a in new]
                temps = []
                for i, (p, a) in enumerate(new):
                    if any(re.search(rf"(?<!\w){re.escape(p)}(?!\w)", b) for b in text[i+1:]):
                        t = self.fresh("n"); self.line(f"var {t} = {a};" if "=>" not in a else f"{self.param_type(p)} {t} = {a};")
                        temps.append((p, t))
                    else: temps.append((p, a))
                late = [x for x in temps if re.fullmatch(r"n(_\d+)?", x[1])]
                for p, a in [x for x in temps if x not in late] + late: self.line(f"{p} = {a};")
            self.line("continue;")
        elif w in ("expr:exception", "expr:axiom"): self.line('throw new InvalidOperationException("unreachable");')
        elif dest is RETURN: s = self.val(e); self.line(f"return {s};")
        else: s = self.val(e); self.line(f"{dest} = {s};")

    def param_type(self, p): raise SystemExit("function argument in a self call: " + p)

    def self_call(self, e):
        l, f = self.loop, e["func"]
        if not l or len(e["args"]) != len(l.params): return False
        return f["what"] == "expr:global" and f["name"] == l.key or f["what"] == "expr:rel" and f["var"] is l.key

    def tail_calls(self, e):
        w = e["what"]
        if w == "expr:apply": return self.self_call(e)
        if w == "expr:let": return self.tail_calls(e["body"])
        if w == "expr:case": return any(self.tail_calls(c["body"]) for c in e["cases"])
        return False

    def case(self, e, dest):
        cases = e["cases"]
        ty = prune(e["expr"]["ty"])
        if not cases: self.line('throw new InvalidOperationException("unreachable");'); return
        ind = self.p.inds[ty[0]]
        if ind.name == "bool":
            s = self.val(e["expr"])
            c = {k["pat"].get("name", "_"): k["body"] for k in cases}
            t, f = c.get("True", c.get("_")), c.get("False", c.get("_"))
            self.branch(lambda: self.stmt(t, dest), f"if ({s})")
            if dest is RETURN: self.stmt(f, dest)
            else: self.branch(lambda: self.stmt(f, dest), "else")
            return
        if len(cases) == 1:
            self.open_single(e)
            self.stmt(cases[0]["body"], dest); return
        s = self.simple(self.val(e["expr"]), ty)
        if len(cases) > 2 and ind.name not in BUILTIN:
            def arms():
                for i, c in enumerate(cases):
                    p = c["pat"]
                    if p["what"] != "pat:constructor": label, x = "default:", None
                    elif ind.is_enum: label, x = f"case {self.p.type_name(ind.name)}.{self.p.ctor_name(p['ctor'])}:", None
                    else:
                        label, x = f"case {self.tag(p['ctor'])}:", None
                    def f():
                        self.arm(c, s, ty)
                        self.stmt(c["body"], dest)
                        if dest is not RETURN: self.line("break;")
                    self.block(f, label)
                if cases[-1]["pat"]["what"] == "pat:constructor":
                    self.line('default: throw new InvalidOperationException("unreachable");')
            self.block(arms, f"switch ({s})" if ind.is_enum else f"switch ({s}.Tag)")
            return
        for i, c in enumerate(cases):
            last = i == len(cases) - 1
            if last:
                def f():
                    self.arm(c, s, ty); self.stmt(c["body"], dest)
                if dest is RETURN: f()
                else: self.branch(f, "else")
            else:
                cond = self.test(c["pat"], s)
                def f():
                    self.arm(c, s, ty); self.stmt(c["body"], dest)
                self.branch(f, ("else " if i and dest is not RETURN else "") + f"if ({cond})")

    def open_single(self, e):
        c = e["cases"][0]
        s = self.val(e["expr"])
        if c["pat"]["what"] == "pat:rel" or any(v.uses for v in c["pat"].get("vars", [])):
            ty = prune(e["expr"]["ty"])
            self.arm(c, self.simple(s, ty), ty)

    def branch(self, f, head):
        self.depth += 1
        _, out = self.capture(f)
        self.depth -= 1
        self.line(head)
        if len(out) == 1 and re.match(r"\s*(return|throw|continue|\w+ = )", out[0]): self.out += out
        else: self.line("{"); self.out += out; self.line("}")

    def test(self, p, s):
        """A condition for a pattern."""
        c = p["ctor"]; n = c.name
        prim = {"nat:O": f"{s} == 0", "nat:S": f"{s} != 0", "N:0": f"{s}.IsZero", "N:pos": f"!{s}.IsZero",
                "Z:0": f"{s}.IsZero", "Z:pos": f"{s}.Sign > 0", "Z:neg": f"{s}.Sign < 0", "pos:H": f"{s}.IsOne",
                "pos:I": f"!{s}.IsEven && !{s}.IsOne", "pos:O": f"{s}.IsEven",
                "str:Empty": f"{s}.Length == 0", "str:Cons": f"{s}.Length != 0"}
        if n in prim: return prim[n]
        if c.ind.is_enum: return f"{s} == {self.p.type_name(c.ind.name)}.{self.p.ctor_name(c)}"
        return self.is_(s, c)

    def arm(self, case, s, ty):
        """Bind the variables of a pattern."""
        p = case["pat"]
        if p["what"] == "pat:rel": p["var"].cs = s; return
        if p["what"] == "pat:wild": return
        c, vs = p["ctor"], p["vars"]
        if not any(v.uses for v in vs): return
        prim = {"nat:S": ["{0} - 1"], "N:pos": ["{0}"], "Z:pos": ["{0}"], "Z:neg": ["-{0}"], "pos:I": ["{0} >> 1"],
                "pos:O": ["{0} >> 1"], "str:Cons": ["{0}[0]", "{0}.Substring(1)"],
                "ascii:Ascii": [f"({{0}} & {1 << i}) != 0" for i in range(8)]}
        if c.name in prim: get = [g.format(s) for g in prim[c.name]]
        else:
            x = s
            if len(c.ind.ctors) > 1:  # the tag has been tested
                x = self.fresh("c")
                self.line(f"var {x} = Unsafe.As<{self.p.ctor_name(c)}{self.p.targs(ty[1])}>({s});")
            get = [f"{x}.{f}" for f in c.fields]
        for v, g in zip(vs, get):
            if v.uses:
                if g == s or v.uses == 1 and re.fullmatch(r"@?\w+(\.\w+)+", g): v.cs = g
                else: self.line(f"{self.p.cs(v.ty)} {self.declare(v)} = {g};")

    # ---- declarations
    def is_(self, s, c):
        return f"{s}.Tag == {self.tag(c)}"
    def tag(self, c): return f"{self.p.type_name(c.ind.name)}Tag.{self.p.ctor_name(c)}"

    def inductive(self, ind):
        p = self.p; name = p.type_name(ind.name)
        tv = "<" + ", ".join(ind.params) + ">" if ind.params else ""
        if ind.is_enum:
            self.line(f"public enum {name} {{ {', '.join(p.ctor_name(c) for c in ind.ctors)} }}"); return
        single = len(ind.ctors) == 1
        if not single:
            self.line(f"public enum {name}Tag {{ {', '.join(p.ctor_name(c) for c in ind.ctors)} }}")
            self.line(f"public abstract class {name}{tv}({name}Tag tag) {{ public readonly {name}Tag Tag = tag; }}")
        for c in ind.ctors:
            n = p.ctor_name(c); base = "" if single else f" : {name}{tv}({self.tag(c)})"
            if not c.args:
                self.line(f"public sealed class {n}{tv}(){base} {{ public static readonly {name}{tv} I = new {n}{tv}(); }}"); continue
            low = [ident(f[0].lower() + f[1:]) for f in c.fields]
            ts = [p.cs(t) for t in c.args]
            self.line(f"public sealed class {n}{tv}({', '.join(f'{t} {x}' for t, x in zip(ts, low))}){base}")
            self.block(lambda: [self.line(f"public readonly {t} {f} = {x};") for t, f, x in zip(ts, c.fields, low)])

    def term(self, d):
        self.names, self.loop = {}, None
        n, lam = ident(d["name"]), d["value"]
        for m in ("n",): self.names[m] = 0
        tv = "<" + ", ".join(d["tvars"]) + ">" if d["tvars"] else ""
        _, res = split(d["ty"], d["params"])
        if d["params"] or d["tvars"]:
            self.body(f"public static {self.p.cs(res)} {n}{tv}", d["name"], lam)
            return
        self.depth += 1
        _, out = self.capture(lambda: self.stmt(lam["body"], RETURN))
        self.depth -= 1
        t = self.p.cs(res)
        if len(out) == 1: self.line(f"public static readonly {t} {n} = {out[0].lstrip()[7:]}")
        else:
            self.line(f"public static readonly {t} {n} = make_{n}();")
            self.line(f"static {t} make_{n}()"); self.line("{"); self.out += out; self.line("}")

def used_types(p):
    seen = set()
    def ty(t):
        t = prune(t)
        if isinstance(t, Meta) or t[0] == "var": return
        if t[0] != "->" and t[0] not in seen:
            seen.add(t[0])
            for c in p.inds[t[0]].ctors:
                for a in c.args: ty(a)
        for a in t[1]: ty(a)
    def walk(x):
        if isinstance(x, dict):
            if "ty" in x: ty(x["ty"])
            for k, v in x.items():
                if k in ("vars", "var"):
                    for w in v if isinstance(v, list) else [v] if v else []: ty(w.ty)
                elif k != "ty": walk(v)
        elif isinstance(x, list):
            for v in x: walk(v)
    for n in p.order: walk(p.terms[n])
    # the runtime needs these
    for n in ("unit", "list", "option", "prod", "comparison"): ty((n, []))
    return seen

def main():
    args = sys.argv[1:]
    while "--state" in args:
        i = args.index("--state"); STATES.add(args[i+1]); del args[i:i+2]
    path, namespace, cls, *roots = args
    with open(path) as f: data = json.load(f)
    p = Program(data["declarations"], roots)
    inf = Infer(p)
    for n in p.order: inf.decl(p.terms[n])
    uncurry(p)
    keep = used_types(p)
    em = Emit(p)
    em.line("// Generated by rocq2cs.py from the Rocq sources. Do not edit.")
    em.line("#nullable disable")
    em.line("using System;"); em.line("using System.Numerics;"); em.line("using System.Runtime.CompilerServices;"); em.line("")
    em.line(f"namespace {namespace};"); em.line("")
    for ind in p.inds.values():
        if ind.name in keep and ind.name not in BUILTIN: em.inductive(ind)
    em.line("")
    def terms():
        for n in p.order: em.term(p.terms[n]); em.line("")
    em.block(terms, f"public static class {cls}")
    print("\n".join(em.out))

sys.setrecursionlimit(1_000_000)
threading.stack_size(1 << 29)
failure = []
def guarded():
    try: main()
    except SystemExit as x: failure.append(str(x))
    except BaseException: import traceback; failure.append(traceback.format_exc())
t = threading.Thread(target=guarded); t.start(); t.join()
if failure: sys.exit(failure[0])
