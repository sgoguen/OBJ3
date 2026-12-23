/-
  Native built-in equations.

  The Lisp prelude uses `bq` equations whose right sides are Lisp code
  (58 of them).  None of the examples defines its own, so the port
  freezes them into this table of Lean functions, keyed by
  `MODULE:operator`.  The prelude file is still read as written; only the
  Lisp right sides are replaced (see `docs/modernization.md`, 2.6).
-/
import Obj3.Core.Rewrite

namespace Obj3

namespace Builtin

def findConst (c : Ctx) (name : String) (module : String) : Option OpId :=
  (c.mod.opsByName.getD name #[]).find? fun o =>
    (c.op o).module == module && (c.op o).arity.isEmpty

def mkBool (c : Ctx) (b : Bool) : Option Term := do
  let o ← findConst c (if b then "true" else "false") "TRUTH-VALUE"
  return .app o #[] (c.op o).coarity true

def bsort (c : Ctx) (n : String) : SortId := c.env.builtinSorts.getD n 0

def mkNat (c : Ctx) (n : Nat) : Term :=
  if n == 0 then .lit (.nat 0) (bsort c "Zero") else .lit (.nat n) (bsort c "NzNat")

def mkInt (c : Ctx) (i : Int) : Term :=
  if i ≥ 0 then mkNat c i.toNat else .lit (.int i) (bsort c "NzInt")

def mkRat (c : Ctx) (num : Int) (den : Nat) : Term :=
  let g := Nat.gcd num.natAbs den
  let num := num / g
  let den := den / g
  if den == 1 then mkInt c num else .lit (.rat num den) (bsort c "NzRat")

def num? : Term → Option (Int × Nat)
  | .lit l _ => l.toRat?
  | _ => none

def int? (t : Term) : Option Int := do
  let (n, d) ← num? t
  if d == 1 then some n else none

def flt? : Term → Option Float
  | .lit (.float f) _ => some f
  | _ => none

def mkFloat (c : Ctx) (f : Float) : Term := .lit (.float f) (bsort c "Float")

def ratAdd (a b : Int × Nat) : Int × Nat := (a.1 * b.2 + b.1 * a.2, a.2 * b.2)
def ratMul (a b : Int × Nat) : Int × Nat := (a.1 * b.1, a.2 * b.2)
def ratLt (a b : Int × Nat) : Bool := a.1 * b.2 < b.1 * a.2
def ratLe (a b : Int × Nat) : Bool := a.1 * b.2 ≤ b.1 * a.2

/-- Lisp `truncate` (round toward zero) and `rem`. -/
def truncDiv (a b : Int) : Int := Int.tdiv a b
def truncRem (a b : Int) : Int := Int.tmod a b

def arith2 (f : Int × Nat → Int × Nat → Int × Nat) : BuiltinFn := fun c vs => do
  let a ← num? vs[0]!; let b ← num? vs[1]!
  let (n, d) := f a b
  return mkRat c n d

def cmp2 (f : Int × Nat → Int × Nat → Bool) : BuiltinFn := fun c vs => do
  let a ← num? vs[0]!; let b ← num? vs[1]!
  mkBool c (f a b)

def int2 (f : Int → Int → Option Int) : BuiltinFn := fun c vs => do
  let a ← int? vs[0]!; let b ← int? vs[1]!
  let r ← f a b
  return mkInt c r

def flt2 (f : Float → Float → Float) : BuiltinFn := fun c vs => do
  let a ← flt? vs[0]!; let b ← flt? vs[1]!
  return mkFloat c (f a b)

def fltCmp (f : Float → Float → Bool) : BuiltinFn := fun c vs => do
  let a ← flt? vs[0]!; let b ← flt? vs[1]!
  mkBool c (f a b)

def flt1 (f : Float → Float) : BuiltinFn := fun c vs => do
  let a ← flt? vs[0]!
  return mkFloat c (f a)

/-- A total order on terms, used to compare modulo commutativity. -/
partial def cmpTerm : Term → Term → Ordering
  | .var a _, .var b _ => compare a b
  | .var .., _ => .lt
  | _, .var .. => .gt
  | .lit a _, .lit b _ => compare (litKey a) (litKey b)
  | .lit .., _ => .lt
  | _, .lit .. => .gt
  | .app o as _ _, .app o' bs _ _ =>
    match compare o o' with
    | .eq =>
      match compare as.size bs.size with
      | .eq => Id.run do
          for i in [0:as.size] do
            let r := cmpTerm as[i]! bs[i]!
            if r != .eq then return r
          return .eq
      | r => r
    | r => r
where
  litKey : Lit → String
    | .nat n => s!"n{n}"
    | .int i => s!"i{i}"
    | .rat n d => s!"r{n}/{d}"
    | .float f => s!"f{f}"
    | .str s => s!"s{s}"

/-- Canonical form modulo AC: flattened (already) with the arguments of
    commutative operators sorted.  Overloaded operators are identified by
    their most general instance. -/
partial def canon (c : Ctx) : Term → Term
  | .app o as s _ =>
    let as' := as.map (canon c)
    let o' := ((c.overloads o).foldl (fun best x =>
      if c.le (c.op best).coarity (c.op x).coarity then x else best) o)
    let as'' := if (c.op o).comm then as'.qsort (fun a b => cmpTerm a b == .lt) else as'
    .app o' as'' s true
  | t => t

def eqModAC (c : Ctx) (a b : Term) : Bool := canon c a == canon c b

/-- Identical up to renaming of overloaded operators (`term$similar`). -/
def similar (c : Ctx) (a b : Term) : Bool := eqModAC c a b

def table : List (String × BuiltinFn) := [
  -- NZNAT
  ("NZNAT:_+_", arith2 ratAdd),
  ("NZNAT:d", int2 fun a b => some (if a == b then 1 else (a - b).natAbs)),
  ("NZNAT:_*_", arith2 ratMul),
  ("NZNAT:quot", int2 fun a b => some (if a > b then truncDiv a b else 1)),
  ("NZNAT:_<_", cmp2 ratLt),
  ("NZNAT:_<=_", cmp2 ratLe),
  ("NZNAT:_>_", cmp2 fun a b => ratLt b a),
  ("NZNAT:_>=_", cmp2 fun a b => ratLe b a),
  ("NZNAT:s_", fun c vs => do let a ← int? vs[0]!; return mkInt c (a + 1)),
  -- NAT
  ("NAT:sd", int2 fun a b => some (a - b).natAbs),
  ("NAT:_quo_", int2 fun a b => if b == 0 then none else some (truncDiv a b)),
  ("NAT:_rem_", int2 fun a b => if b == 0 then none else some (truncRem a b)),
  ("NAT:_divides_", fun c vs => do
      let a ← int? vs[0]!; let b ← int? vs[1]!
      if a == 0 then none else mkBool c (truncRem b a == 0)),
  ("NAT:p_", fun c vs => do let a ← int? vs[0]!; return mkInt c (a - 1)),
  -- INT
  ("INT:-_", fun c vs => do let (n, d) ← num? vs[0]!; return mkRat c (-n) d),
  ("INT:_+_", arith2 ratAdd),
  ("INT:_*_", arith2 ratMul),
  ("INT:_quo_", int2 fun a b => if b == 0 then none else some (truncDiv a b)),
  ("INT:_rem_", int2 fun a b => if b == 0 then none else some (truncRem a b)),
  ("INT:_divides_", fun c vs => do
      let a ← int? vs[0]!; let b ← int? vs[1]!
      if a == 0 then none else mkBool c (truncRem b a == 0)),
  ("INT:_<_", cmp2 ratLt),
  ("INT:_<=_", cmp2 ratLe),
  ("INT:_>_", cmp2 fun a b => ratLt b a),
  ("INT:_>=_", cmp2 fun a b => ratLe b a),
  -- RAT
  ("RAT:-_", fun c vs => do let (n, d) ← num? vs[0]!; return mkRat c (-n) d),
  ("RAT:_+_", arith2 ratAdd),
  ("RAT:_*_", arith2 ratMul),
  ("RAT:_/_", fun c vs => do
      let (a, b) ← num? vs[0]!; let (x, y) ← num? vs[1]!
      if x == 0 then none else
      let num := a * y
      let den := (b : Int) * x
      let (num, den) := if den < 0 then (-num, -den) else (num, den)
      return mkRat c num den.toNat),
  ("RAT:_rem_", fun c vs => do
      let (a, b) ← num? vs[0]!; let (x, y) ← num? vs[1]!
      if x == 0 then none else
      -- a/b - truncate(a/b / x/y) * x/y
      let q := truncDiv (a * y) (b * x)
      let (n, d) := ratAdd (a, b) (-(q * x), y)
      return mkRat c n d),
  ("RAT:_<_", cmp2 ratLt),
  ("RAT:_<=_", cmp2 ratLe),
  ("RAT:_>_", cmp2 fun a b => ratLt b a),
  ("RAT:_>=_", cmp2 fun a b => ratLe b a),
  -- TRUTH / IDENTICAL
  ("TRUTH:_==_", fun c vs => mkBool c (eqModAC c vs[0]! vs[1]!)),
  ("TRUTH:_=/=_", fun c vs => mkBool c (!eqModAC c vs[0]! vs[1]!)),
  ("IDENTICAL:_===_", fun c vs => mkBool c (similar c vs[0]! vs[1]!)),
  ("IDENTICAL:_=/==_", fun c vs => mkBool c (!similar c vs[0]! vs[1]!)),
  -- ID / QIDL
  ("ID:_<_", fun c vs => match vs[0]!, vs[1]! with
      | .lit (.str a) _, .lit (.str b) _ => mkBool c (decide (a < b))
      | _, _ => none),
  ("QIDL:_<_", fun c vs => match vs[0]!, vs[1]! with
      | .lit (.str a) _, .lit (.str b) _ => mkBool c (decide (a < b))
      | _, _ => none),
  -- FLOAT
  ("FLOAT:_+_", flt2 (· + ·)),
  ("FLOAT:-_", flt1 (fun x => -x)),
  ("FLOAT:_-_", flt2 (· - ·)),
  ("FLOAT:_*_", flt2 (· * ·)),
  ("FLOAT:_/_", flt2 (· / ·)),
  ("FLOAT:exp", flt1 Float.exp),
  ("FLOAT:log", flt1 Float.log),
  ("FLOAT:sqrt", flt1 Float.sqrt),
  ("FLOAT:abs", flt1 Float.abs),
  ("FLOAT:sin", flt1 Float.sin),
  ("FLOAT:cos", flt1 Float.cos),
  ("FLOAT:atan", flt1 Float.atan),
  ("FLOAT:pi", fun c _ => some (mkFloat c 3.141592653589793)),
  ("FLOAT:_<_", fltCmp (· < ·)),
  ("FLOAT:_<=_", fltCmp (· ≤ ·)),
  ("FLOAT:_>_", fltCmp (· > ·)),
  ("FLOAT:_>=_", fltCmp (· ≥ ·))
]

def lookup (name : String) : Option BuiltinFn :=
  (table.find? (·.1 == name)).map (·.2)

end Builtin
end Obj3
