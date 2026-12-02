/-
  Building modules: sorts, subsorts, operators with attributes, variables
  and equations, imports.  Corresponds to `top/module_*.lsp`.

  A module under construction is an ordinary `Module` value; derived data
  (subsort closure, parse dictionary) is recomputed by `refresh` before
  each term is parsed.
-/
import Obj3.Front.Parser
import Obj3.Front.Builtins
import Obj3.Front.Print

namespace Obj3

/-- Reflexive-transitive closure and connected components of the
    subsort relation. -/
def computeOrder (sorts : Array SortId) (subs : Array (SortId × SortId)) :
    Std.HashSet (SortId × SortId) × Std.HashMap SortId Nat := Id.run do
  let n := sorts.size
  let idx : Std.HashMap SortId Nat := Id.run do
    let mut m := {}
    for i in [0:n] do m := m.insert sorts[i]! i
    return m
  let mut mat : Array (Array Bool) := Array.replicate n (Array.replicate n false)
  for i in [0:n] do mat := mat.set! i (mat[i]!.set! i true)
  for (a, b) in subs do
    match idx.get? a, idx.get? b with
    | some i, some j => mat := mat.set! i (mat[i]!.set! j true)
    | _, _ => pure ()
  for k in [0:n] do
    for i in [0:n] do
      if mat[i]![k]! then
        for j in [0:n] do
          if mat[k]![j]! && !mat[i]![j]! then
            mat := mat.set! i (mat[i]!.set! j true)
  let mut le : Std.HashSet (SortId × SortId) := {}
  for i in [0:n] do
    for j in [0:n] do
      if mat[i]![j]! then le := le.insert (sorts[i]!, sorts[j]!)
  -- components by union-find on the undirected relation
  let mut comp : Array Nat := (List.range n).toArray
  let rec find (comp : Array Nat) (i : Nat) (fuel : Nat) : Nat :=
    match fuel with
    | 0 => i
    | fuel+1 => if comp[i]! == i then i else find comp comp[i]! fuel
  for i in [0:n] do
    for j in [0:n] do
      if mat[i]![j]! then
        let ri := find comp i n
        let rj := find comp j n
        if ri != rj then comp := comp.set! ri rj
  let mut cm : Std.HashMap SortId Nat := {}
  for i in [0:n] do cm := cm.insert sorts[i]! (find comp i n)
  return (le, cm)

def syntacticKey (info : OpInfo) : Option String :=
  match info.name with
  | "_" :: "_" :: _ => none
  | "_" :: t :: _ => some t
  | t :: _ => some t
  | [] => none

/-- Recompute derived data of a module. -/
def Module.refresh (env : Env) (m : Module) : Module := Id.run do
  let (le, comp) := computeOrder m.sorts m.subs
  let mut m := { m with le, comp }
  let mut byName : Std.HashMap String (Array OpId) := {}
  for o in m.ops do
    let k := env.ops[o]!.nameKey
    byName := byName.insert k ((byName.getD k #[]).push o)
  m := { m with opsByName := byName }
  let c : Ctx := { env, mod := m }
  -- parse dictionary: keep only the most general version of each family
  let mut dict : Std.HashMap String (Array OpId) := {}
  let mut juxt : Array OpId := #[]
  for o in m.ops do
    let info := env.ops[o]!
    if info.retract.isSome then continue
    -- skip if a more general overloaded version exists
    let general := (c.overloads o).all fun o' =>
      o' == o ||
      (let i' := env.ops[o']!
       !(c.le info.coarity i'.coarity &&
         (List.range info.arity.size).all (fun i => c.le info.arity[i]! i'.arity[i]!) &&
         (info.coarity != i'.coarity || (List.range info.arity.size).any (fun i => info.arity[i]! != i'.arity[i]!))))
    if !general then continue
    -- operators hidden by a view's alias for the same operator
    if info.aliasOf.isNone && m.ops.any (fun o2 => o2 != o && env.ops[o2]!.aliasOf.isSome && c.sameOp o o2) then
      continue
    match syntacticKey info with
    | some k => dict := dict.insert k ((dict.getD k #[]).push o)
    | none => juxt := juxt.push o
  return { m with parseDict := dict, juxt }

/-- Default precedence and argument levels, as `mod_eval$$compute_op_form`. -/
def computeForm (name : List String) (arity : Array SortId) (assoc : Bool)
    (precDecl : Option Nat) (gatherDecl : Option (List String)) :
    Nat × Array FormItem × Bool := Id.run do
  let isStandard := !name.contains "_"
  let isPrefixUnary := name.getLast? == some "_" && !(name.dropLast.contains "_")
  let gather : List String :=
    match gatherDecl with
    | some g => g
    | none =>
      if isStandard then arity.toList.map (fun _ => "&")
      else if isPrefixUnary then ["E"]
      else if assoc then ["e", "E"]
      else arity.toList.map (fun _ => "E")
  let prec : Nat :=
    match precDecl with
    | some p => p
    | none =>
      if isStandard then 0
      else if name.head? != some "_" && name.getLast? != some "_" then 0
      else if isPrefixUnary then 15
      else 41
  let lower := if prec == 0 then 0 else prec - 1
  let pat : List String :=
    if isStandard then
      if arity.isEmpty then name
      else name ++ ["("] ++ (List.intersperse "," (arity.toList.map (fun _ => "_"))) ++ [")"]
    else name
  let mut form : Array FormItem := #[]
  let mut ar := arity.toList
  let mut g := gather
  let mut last : Option String := none
  let mut rest := pat
  while !rest.isEmpty do
    let cur := rest.head!
    let next := rest.tail.head?
    if cur == "_" then
      match ar with
      | s :: ar' =>
        let lvl :=
          if g.head? == some "&" then maxPrec
          else if (last.isSome && last != some "_") && (next.isSome && next != some "_") then maxPrec
          else if g.head? == some "e" then lower
          else if g.head? == some "E" then prec
          else 0
        form := form.push (.arg lvl s)
        ar := ar'
        g := g.tail
      | [] => pure ()
    else form := form.push (.tok cur)
    last := some cur
    rest := rest.tail
  return (prec, form, isStandard)

end Obj3
