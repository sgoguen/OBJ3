/-
  The OBJ3 mixfix term parser.

  This follows the algorithm of `parser/parser.lsp` (Megrelis and
  Winkler): a precedence-driven, all-parses mixfix parser over the
  operator table of the current module.

  * `getTerm` reads an initial term: a variable, a built-in constant, a
    parenthesized term (with optional qualification `(t).S`), or an
    "antefix" operator (one whose form starts with a token).
  * `continuing` extends a term to the right with "latefix" operators
    (form `_ tok ...`) or juxtaposition operators (form `_ _ ...`).
  * Every alternative is kept; the caller picks the complete parses,
    preferring well-defined ones.

  Precedences run from 0 to 127; an operator may be used where the level
  constraint is at least its precedence.
-/
import Obj3.Core.Basic

namespace Obj3

def maxPrec : Nat := 127

/-- A parsed term, with the "ill-defined" mark (some argument sort is not
    below the operator's arity, so a retract is needed). -/
structure PT where
  term : Term
  ill : Bool := false
  deriving Inhabited

/-- One partial parse: term, its precedence level, and the position of
    the first unread token. -/
structure Part where
  pt : PT
  level : Nat
  pos : Nat
  deriving Inhabited

structure PCtx where
  ctx : Ctx
  toks : Array String
  /-- variables visible here: declared module variables plus extra ones -/
  vars : Std.HashMap String SortId
  deriving Inhabited

namespace PCtx

def syntacticType (p : PCtx) (o : OpId) : String :=
  let nm := (p.ctx.op o).name
  match nm with
  | "_" :: "_" :: _ => "juxt"
  | "_" :: _ => "latefix"
  | _ => "antefix"

def isNumeric (s : String) : Bool := s.length > 0 && s.all Char.isDigit

/-- Built-in constants for a token, in the sorts available in the module. -/
def builtinConsts (p : PCtx) (tok : String) : Array Term := Id.run do
  let env := p.ctx.env
  let bs := p.ctx.mod.builtins
  let has (n : String) := bs.contains n
  let srt (n : String) := env.builtinSorts.getD n 0
  let mut res := #[]
  if isNumeric tok then
    let n := tok.toNat!
    if n == 0 then
      if has "Zero" then res := res.push (.lit (.nat 0) (srt "Zero"))
    else if has "NzNat" then res := res.push (.lit (.nat n) (srt "NzNat"))
  else if tok.length ≥ 2 && tok.front == '-' && isNumeric (tok.drop 1) && has "NzInt" then
    let n := (tok.drop 1).toNat!
    if n != 0 then res := res.push (.lit (.int (-(n : Int))) (srt "NzInt"))
  if has "NzRat" then
    let body := if tok.front == '-' then tok.drop 1 else tok
    match body.splitOn "/" with
    | [a, b] =>
      if isNumeric a && isNumeric b && a.toNat! != 0 && b.toNat! != 0 then
        let num : Int := if tok.front == '-' then -(a.toNat! : Int) else a.toNat!
        let den := b.toNat!
        let g := Nat.gcd num.natAbs den
        let num' := num / g
        let den' := den / g
        if den' == 1 then
          res := res.push (if num' > 0 then .lit (.nat num'.toNat) (srt "NzNat")
                           else .lit (.int num') (srt "NzInt"))
        else res := res.push (.lit (.rat num' den') (srt "NzRat"))
    | _ => pure ()
  if has "Id" && tok.length ≥ 1 && tok.front.isAlpha then
    res := res.push (.lit (.str tok) (srt "Id"))
  if has "QId" && tok.length ≥ 2 && tok.front == '\'' && (tok.get ⟨1⟩).isAlpha then
    res := res.push (.lit (.str tok) (srt "QId"))
  if has "Float" && tok.length ≥ 2 && tok.any (· == '.') &&
      (tok.front.isDigit || tok.front == '-') &&
      (tok.toList.all fun ch => ch.isDigit || ch == '.' || ch == '-' || ch == 'e' || ch == 'E') then
    match tok.splitOn "." with
    | [a, b] =>
      let neg := a.startsWith "-"
      let a' := if neg then a.drop 1 else a
      if isNumeric a' && isNumeric b then
        let v := (a'.toNat!).toFloat + (b.toNat!).toFloat / (10.0 ^ b.length.toFloat)
        res := res.push (.lit (.float (if neg then -v else v)) (srt "Float"))
    | _ => pure ()
  return res

def tok? (p : PCtx) (i : Nat) : Option String := p.toks[i]?

def lookup (p : PCtx) (tok : String) : Array OpId :=
  p.ctx.mod.parseDict.getD tok #[]

/-- Sort of a parsed term (the coarity of its head for ill-defined ones). -/
def sortOf (pt : PT) : SortId := pt.term.sort

def checkOperator (p : PCtx) (t0 : PT) (level0 : Nat) (o : OpId) : Bool :=
  match (p.ctx.op o).form[0]? with
  | some (FormItem.arg prec srt) => level0 ≤ prec && (p.ctx.le (sortOf t0) srt || p.ctx.le srt (sortOf t0) || p.ctx.sameComp (sortOf t0) srt)
  | _ => false

def juxtOps (p : PCtx) (t0 : PT) (level0 levelC : Nat) : Array OpId :=
  p.ctx.mod.juxt.filter fun o => (p.ctx.op o).prec ≤ levelC && p.checkOperator t0 level0 o

def compatible (p : PCtx) (s sortC : SortId) : Bool :=
  sortC == p.ctx.env.universal || p.ctx.le s sortC || p.ctx.le sortC s || p.ctx.sameComp s sortC

/-- Build terms for operator `o` with collected arguments. -/
def makeTerms (p : PCtx) (o : OpId) (accs : Array (Array PT × Nat)) : Array Part :=
  let info := p.ctx.op o
  accs.map fun (args, pos) =>
    let argSorts := args.map sortOf
    let ok := (List.range info.arity.size).all fun i =>
      match argSorts[i]? with
      | some s => p.ctx.le s info.arity[i]!
      | none => false
    let anyIll := args.any (·.ill)
    let terms := args.map (·.term)
    if ok then
      let o' := p.ctx.lowestOp o argSorts
      let info' := p.ctx.op o'
      ⟨⟨.app o' terms (polySort p.ctx info' terms) false, anyIll⟩, info.prec, pos⟩
    else
      ⟨⟨.app o terms info.coarity false, true⟩, info.prec, pos⟩

def findSort (p : PCtx) (n : String) : Option SortId :=
  p.ctx.mod.sorts.find? (fun s => p.ctx.sortName s == n)

/-- A sort qualification `.S` (or `. S`) after a parenthesized term. -/
def qualification (p : PCtx) (pos : Nat) : Option (SortId × Nat) :=
  match p.tok? pos with
  | some t =>
    if t.startsWith "." && t.length > 1 then
      (findSort p (t.drop 1)).map (·, pos + 1)
    else if t == "." then
      match p.tok? (pos + 1) with
      | some s => (findSort p s).map (·, pos + 2)
      | none => none
    else none
  | none => none


mutual

partial def parse (p : PCtx) (pos levelC : Nat) (sortC : SortId) : Array Part :=
  if pos ≥ p.toks.size then #[] else
  let firsts := p.getTerm pos levelC
  p.continuing firsts levelC sortC

partial def continuing (p : PCtx) (parts : Array Part) (levelC : Nat) (sortC : SortId) : Array Part :=
  parts.foldl (fun acc e =>
    let here := if p.compatible (sortOf e.pt) sortC then #[e] else #[]
    acc ++ here ++ p.continue1 e levelC sortC) #[]

partial def continue1 (p : PCtx) (e : Part) (levelC : Nat) (sortC : SortId) : Array Part :=
  match p.tok? e.pos with
  | none => #[]
  | some tok =>
    let choice := p.chooseOps e tok levelC
    choice.foldl (fun acc o =>
      let res := p.finishForOp e o
      if res.isEmpty then acc else acc ++ p.continuing res levelC sortC) #[]

partial def chooseOps (p : PCtx) (e : Part) (tok : String) (levelC : Nat) : Array OpId :=
  if tok == "(" then p.juxtOps e.pt e.level levelC
  else if tok == ")" || tok == "," then #[]
  else
    let entries := p.lookup tok
    let isVarLike := p.vars.contains tok || !(p.builtinConsts tok).isEmpty
    let fromOps := entries.foldl (fun acc o =>
      match p.syntacticType o with
      | "antefix" =>
        if (p.ctx.op o).prec ≤ levelC then acc ++ p.juxtOps e.pt e.level levelC else acc
      | "latefix" =>
        if (p.ctx.op o).prec ≤ levelC && p.checkOperator e.pt e.level o then acc.push o else acc
      | _ => acc) #[]
    let all := if isVarLike then fromOps ++ p.juxtOps e.pt e.level levelC else fromOps
    -- remove duplicates
    all.foldl (fun acc o => if acc.contains o then acc else acc.push o) #[]

partial def finishForOp (p : PCtx) (e : Part) (o : OpId) : Array Part :=
  let form := (p.ctx.op o).form
  let rest := form.extract 1 form.size
  let accs := p.collectArgs #[(#[e.pt], e.pos)] rest.toList
  if accs.isEmpty then #[] else p.makeTerms o accs

partial def collectArgs (p : PCtx) (accs : Array (Array PT × Nat)) (form : List FormItem) :
    Array (Array PT × Nat) :=
  match form with
  | [] => accs
  | item :: rest =>
    let accs' := match item with
      | .tok s => accs.filterMap fun (args, pos) =>
          if p.tok? pos == some s then some (args, pos + 1) else none
      | .arg prec srt => accs.foldl (fun acc (args, pos) =>
          if pos ≥ p.toks.size then acc else
          let parts := p.parse pos prec srt
          acc ++ parts.map fun part => (args.push part.pt, part.pos)) #[]
    if accs'.isEmpty then #[] else p.collectArgs accs' rest

partial def getTerm (p : PCtx) (pos levelC : Nat) : Array Part :=
  match p.tok? pos with
  | none => #[]
  | some "(" => p.getParenthesized (pos + 1)
  | some ")" => #[]
  | some "," => #[]
  | some tok =>
    let fromVars : Array Part := match p.vars.get? tok with
      | some s => #[⟨⟨.var tok s, false⟩, 0, pos + 1⟩]
      | none => #[]
    let fromBuiltins := (p.builtinConsts tok).map fun t => (⟨⟨t, false⟩, 0, pos + 1⟩ : Part)
    let fromOps := (p.lookup tok).foldl (fun acc o =>
      if p.syntacticType o == "antefix" && (p.ctx.op o).prec ≤ levelC then
        let form := (p.ctx.op o).form
        let rest := form.extract 1 form.size
        let accs := p.collectArgs #[(#[], pos + 1)] rest.toList
        if accs.isEmpty then acc else acc ++ p.makeTerms o accs
      else acc) #[]
    fromVars ++ fromBuiltins ++ fromOps

partial def getParenthesized (p : PCtx) (pos : Nat) : Array Part :=
  let parts := p.parse pos maxPrec p.ctx.env.universal
  parts.foldl (fun acc part =>
    if p.tok? part.pos == some ")" then
      -- qualification (t).S
      match p.qualification (part.pos + 1) with
      | some (srt, next) =>
        if p.ctx.le (sortOf part.pt) srt then acc.push ⟨part.pt, 0, next⟩ else acc
      | none => acc.push ⟨part.pt, 0, part.pos + 1⟩
    else acc) #[]

end

end PCtx

/-- Insert retracts where an argument's sort is not below the arity, and
    flatten associative operators (`parse$convert`). -/
partial def convertParse (c : Ctx) (mkRetract : SortId → SortId → OpId) : Term → Term
  | .app o args _ _ =>
    let args' := args.map (convertParse c mkRetract)
    let info := c.op o
    let args'' := (List.range args'.size).toArray.map fun i =>
      let a := args'[i]!
      match info.arity[i]? with
      | some s =>
        if c.le a.sort s then a
        else
          let r := mkRetract a.sort s
          .app r #[a] s false
      | none => a
    mkApp c o args''
  | t => t

/-- Parse a token list to all complete parses (well-defined ones first). -/
def parseAll (p : PCtx) (sortC : SortId) : Array PT :=
  let parts := p.parse 0 maxPrec sortC
  let complete := parts.filter (·.pos == p.toks.size)
  let well := complete.filter (!·.pt.ill)
  (if well.isEmpty then complete else well).map (·.pt)

end Obj3
