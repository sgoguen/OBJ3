/-
  A small, proven checker for rewrite certificates.

  The logic is many-sorted-erased equational logic modulo associativity
  and commutativity.  Terms are variadic: an application of an
  associative operator may have any number of arguments and stands for
  the right-nested binary term.  `Derives S E t u` says that `t = u`
  follows from the equations `E`, where the operators marked associative
  in `S` may be flattened and those marked commutative may have their
  arguments permuted.

  The checker (`check`) replays a certificate: a list of rewrite steps,
  each naming an equation, a substitution, a position and, for steps
  inside an associative operator, the arguments around the redex.
  The redex and the replacement are compared with the equation instance
  through canonical forms (flattened, arguments of commutative operators
  sorted), and `check_sound` proves that every
  accepted certificate denotes a derivation.  Nothing in the rewrite
  engine has to be trusted for this: a wrong certificate is rejected.
-/

namespace Obj3.Cert

inductive T where
  | var (x : String)
  | app (f : String) (args : List T)
  deriving Repr, Inhabited

mutual
def T.decEq : (a b : T) → Decidable (a = b)
  | .var x, .var y =>
    if h : x = y then isTrue (h ▸ rfl) else isFalse (by intro e; cases e; exact h rfl)
  | .var _, .app _ _ => isFalse (by intro e; cases e)
  | .app _ _, .var _ => isFalse (by intro e; cases e)
  | .app f as, .app g bs =>
    if h : f = g then
      match T.decEqList as bs with
      | isTrue h2 => isTrue (by subst h; subst h2; rfl)
      | isFalse h2 => isFalse (by intro e; cases e; exact h2 rfl)
    else isFalse (by intro e; cases e; exact h rfl)
def T.decEqList : (as bs : List T) → Decidable (as = bs)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse (by intro e; cases e)
  | _ :: _, [] => isFalse (by intro e; cases e)
  | a :: as, b :: bs =>
    match T.decEq a b, T.decEqList as bs with
    | isTrue h1, isTrue h2 => isTrue (by subst h1; subst h2; rfl)
    | isFalse h1, _ => isFalse (by intro e; cases e; exact h1 rfl)
    | _, isFalse h2 => isFalse (by intro e; cases e; exact h2 rfl)
end

instance : DecidableEq T := T.decEq

abbrev Subst := List (String × T)

def lookup (σ : Subst) (x : String) : Option T := (σ.find? (·.1 == x)).map (·.2)

def T.subst (σ : Subst) : T → T
  | .var x => (lookup σ x).getD (.var x)
  | .app f as => .app f (as.map (T.subst σ))

/-- An equation `lhs = rhs if c₁ ∧ … ∧ cₙ`, each condition a pair of
    terms that must be provably equal. -/
structure Eqn where
  lhs : T
  rhs : T
  conds : List (T × T) := []
  deriving Repr, Inhabited

structure Sig where
  assoc : String → Bool
  comm : String → Bool

inductive Derives (S : Sig) (E : List Eqn) : T → T → Prop
  | refl (t : T) : Derives S E t t
  | symm {a b : T} : Derives S E a b → Derives S E b a
  | trans {a b c : T} : Derives S E a b → Derives S E b c → Derives S E a c
  | cong (f : String) (xs ys : List T) {a b : T} :
      Derives S E a b → Derives S E (.app f (xs ++ a :: ys)) (.app f (xs ++ b :: ys))
  | inst (e : Eqn) (σ : Subst) : e ∈ E →
      (∀ c ∈ e.conds, Derives S E (c.1.subst σ) (c.2.subst σ)) →
      Derives S E (e.lhs.subst σ) (e.rhs.subst σ)
  | perm (f : String) {as bs : List T} : S.comm f = true → as.Perm bs →
      Derives S E (.app f as) (.app f bs)
  | flat (f : String) (xs ys zs : List T) : S.assoc f = true → 2 ≤ ys.length →
      Derives S E (.app f (xs ++ .app f ys :: zs)) (.app f (xs ++ ys ++ zs))

/-! ## Canonical forms -/

def keyOf : T → String
  | .var x => "?" ++ x
  | .app f as => "(" ++ f ++ String.join (as.map (fun a => " " ++ keyOf a)) ++ ")"

def keyLe (a b : T) : Bool := decide (keyOf a ≤ keyOf b)

def flatten (f : String) : List T → List T
  | [] => []
  | .var x :: bs => .var x :: flatten f bs
  | .app g cs :: bs =>
    if g = f ∧ 2 ≤ cs.length then cs ++ flatten f bs else .app g cs :: flatten f bs

def norm (S : Sig) (f : String) (bs : List T) : T :=
  let bs1 := if S.assoc f then flatten f bs else bs
  .app f (if S.comm f then bs1.mergeSort keyLe else bs1)

def canon (S : Sig) : T → T
  | .var x => .var x
  | .app f as => norm S f (as.map (canon S))

section
variable {S : Sig} {E : List Eqn}

theorem congMap (f : String) (g : T → T) :
    ∀ (as xs : List T), (∀ a ∈ as, Derives S E a (g a)) →
      Derives S E (.app f (xs ++ as)) (.app f (xs ++ as.map g))
  | [], xs, _ => by simpa using Derives.refl _
  | a :: as, xs, h => by
    have h1 : Derives S E (.app f (xs ++ a :: as)) (.app f (xs ++ g a :: as)) :=
      .cong f xs as (h a (by simp))
    have h2 := congMap f g as (xs ++ [g a]) (fun b hb => h b (by simp [hb]))
    simp only [List.append_assoc, List.singleton_append] at h2
    simpa using Derives.trans h1 h2

theorem flatten_derives (f : String) (hf : S.assoc f = true) :
    ∀ (bs xs : List T), Derives S E (.app f (xs ++ bs)) (.app f (xs ++ flatten f bs))
  | [], xs => by simpa [flatten] using Derives.refl _
  | .var x :: bs, xs => by
    have := flatten_derives f hf bs (xs ++ [.var x])
    simpa [flatten] using this
  | .app g cs :: bs, xs => by
    by_cases h : g = f ∧ 2 ≤ cs.length
    · obtain ⟨rfl, hl⟩ := h
      have h1 : Derives S E (.app g (xs ++ .app g cs :: bs)) (.app g (xs ++ cs ++ bs)) :=
        .flat g xs cs bs hf hl
      have h2 := flatten_derives g hf bs (xs ++ cs)
      simp only [flatten, hl, and_self, if_true]
      simp only [List.append_assoc] at h1 h2
      exact .trans h1 h2
    · have := flatten_derives f hf bs (xs ++ [.app g cs])
      simp only [flatten, h, if_false]
      simpa using this

theorem norm_derives (f : String) (bs : List T) : Derives S E (.app f bs) (norm S f bs) := by
  unfold norm
  generalize hb : (if S.assoc f then flatten f bs else bs) = bs1
  have h1 : Derives S E (.app f bs) (.app f bs1) := by
    subst hb
    split
    · next hf => simpa using flatten_derives (E := E) f hf bs []
    · exact .refl _
  refine .trans h1 ?_
  by_cases hc : S.comm f = true
  · simp only [hc, if_true]; exact .perm f hc (List.mergeSort_perm _ _).symm
  · simp only [hc]; exact .refl _

theorem canon_derives : ∀ t, Derives S E t (canon S t)
  | .var x => by simp only [canon]; exact .refl _
  | .app f as => by
    have h1 : Derives S E (.app f as) (.app f (as.map (canon S))) := by
      simpa using congMap (S := S) (E := E) f (canon S) as [] (fun a _ => canon_derives a)
    simp only [canon]
    exact .trans h1 (norm_derives f _)

theorem canon_eq {a b : T} (h : canon S a = canon S b) : Derives S E a b :=
  .trans (canon_derives a) (h ▸ .symm (canon_derives b))

end

/-! ## Positions -/

def getAt : T → List Nat → Option T
  | t, [] => some t
  | .var _, _ :: _ => none
  | .app _ as, i :: p =>
    match as[i]? with
    | some a => getAt a p
    | none => none

def replaceAt : T → List Nat → T → T
  | _, [], s => s
  | .var x, _ :: _, _ => .var x
  | .app f as, i :: p, s =>
    match as[i]? with
    | some a => .app f (as.set i (replaceAt a p s))
    | none => .app f as

theorem split_at {as : List T} {i : Nat} {a : T} (h : as[i]? = some a) :
    as = as.take i ++ a :: as.drop (i+1) ∧
    ∀ b, as.set i b = as.take i ++ b :: as.drop (i+1) := by
  rw [List.getElem?_eq_some_iff] at h
  obtain ⟨hi, rfl⟩ := h
  refine ⟨?_, fun b => ?_⟩
  · rw [List.getElem_cons_drop]; exact (List.take_append_drop i as).symm
  · rw [List.set_eq_take_append_cons_drop]; simp [hi]

theorem replace_derives {S : Sig} {E : List Eqn} {s s' : T} (hs : Derives S E s s') :
    ∀ (p : List Nat) (t : T), getAt t p = some s → Derives S E t (replaceAt t p s')
  | [], t, h => by simp [getAt] at h; subst h; simpa [replaceAt] using hs
  | _ :: _, .var _, h => by simp [getAt] at h
  | i :: p, .app f as, h => by
    simp only [getAt] at h
    split at h
    · next a ha =>
      have ih := replace_derives hs p a h
      simp only [replaceAt, ha]
      obtain ⟨e1, e2⟩ := split_at ha
      rw [e2]
      have := Derives.cong (S := S) (E := E) f (as.take i) (as.drop (i+1)) ih
      rw [← e1] at this
      exact this
    · simp at h

/-! ## Certificates -/

structure CStep where
  rule : Nat
  σ : Subst
  path : List Nat := []
  before : List T := []
  after : List T := []
  conds : List Nat := []
  /-- The term placed at `path`, if it differs from the instantiated
      right side by flattening or argument order only. -/
  node : Option T := none
  deriving Repr, Inhabited

structure CondCert where
  lhs : T
  rhs : T
  steps : List CStep
  deriving Repr, Inhabited

structure Cert where
  /-- Equations taken on trust, such as the results of built-in
      arithmetic.  The soundness theorem is relative to them. -/
  trusted : List Eqn := []
  conds : List CondCert := []
  start : T
  result : T
  steps : List CStep
  deriving Repr, Inhabited

def condsOk (S : Sig) (facts : List (T × T)) (σ : Subst) : List (T × T) → List Nat → Bool
  | [], [] => true
  | c :: cs, k :: ks =>
    (match facts[k]? with
     | some (a, b) => canon S a == canon S (c.1.subst σ) && canon S b == canon S (c.2.subst σ)
     | none => false) && condsOk S facts σ cs ks
  | _, _ => false

def redexes (S : Sig) (st : CStep) (l r : T) : Option (T × T) :=
  if st.before.isEmpty && st.after.isEmpty then some (l, r)
  else match l with
    | .app f ls =>
      if S.assoc f && 2 ≤ ls.length then
        some (.app f (st.before ++ ls ++ st.after), .app f (st.before ++ r :: st.after))
      else none
    | _ => none

def step (S : Sig) (E : List Eqn) (facts : List (T × T)) (cur : T) (st : CStep) : Option T :=
  match E[st.rule]? with
  | none => none
  | some e =>
    if condsOk S facts st.σ e.conds st.conds then
      match redexes S st (e.lhs.subst st.σ) (e.rhs.subst st.σ) with
      | some (lt, rt) =>
        match getAt cur st.path with
        | some sub =>
          if canon S sub == canon S lt && canon S (st.node.getD rt) == canon S rt then
            some (replaceAt cur st.path (st.node.getD rt))
          else none
        | none => none
      | none => none
    else none

def run (S : Sig) (E : List Eqn) (facts : List (T × T)) : T → List CStep → Option T
  | t, [] => some t
  | t, st :: sts =>
    match step S E facts t st with
    | some u => run S E facts u sts
    | none => none

def buildFacts (S : Sig) (E : List Eqn) : List (T × T) → List CondCert → Option (List (T × T))
  | facts, [] => some facts
  | facts, c :: cs =>
    match run S E facts c.lhs c.steps with
    | some u => if canon S u == canon S c.rhs then buildFacts S E (facts ++ [(c.lhs, c.rhs)]) cs else none
    | none => none

def check (S : Sig) (E : List Eqn) (c : Cert) : Bool :=
  match buildFacts S (E ++ c.trusted) [] c.conds with
  | some facts =>
    match run S (E ++ c.trusted) facts c.start c.steps with
    | some u => canon S u == canon S c.result
    | none => false
  | none => false

/-! ## Soundness -/

section
variable {S : Sig} {E : List Eqn}

def FactsOk (S : Sig) (E : List Eqn) (facts : List (T × T)) : Prop :=
  ∀ p ∈ facts, Derives S E p.1 p.2

theorem condsOk_sound {facts : List (T × T)} (hf : FactsOk S E facts) (σ : Subst) :
    ∀ (cs : List (T × T)) (ks : List Nat), condsOk S facts σ cs ks = true →
      ∀ c ∈ cs, Derives S E (c.1.subst σ) (c.2.subst σ)
  | [], [], _ => by simp
  | [], _ :: _, h => by simp [condsOk] at h
  | _ :: _, [], h => by simp [condsOk] at h
  | c :: cs, k :: ks, h => by
    simp only [condsOk, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    intro c' hc'
    simp only [List.mem_cons] at hc'
    rcases hc' with rfl | hc'
    · split at h1
      · next a b hab =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h1
        have hp := hf (a, b) (List.mem_of_getElem? hab)
        exact .trans (.symm (canon_eq h1.1)) (.trans hp (canon_eq h1.2))
      · simp at h1
    · exact condsOk_sound hf σ cs ks h2 c' hc'

theorem redexes_sound {st : CStep} {l r lt rt : T} (hlr : Derives S E l r)
    (h : redexes S st l r = some (lt, rt)) : Derives S E lt rt := by
  unfold redexes at h
  split at h
  · simp at h; obtain ⟨rfl, rfl⟩ := h; exact hlr
  · split at h
    · next f ls =>
      split at h
      · next hc =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have h1 : Derives S E (.app f (st.before ++ ls ++ st.after))
            (.app f (st.before ++ .app f ls :: st.after)) := .symm (.flat f _ _ _ hc.1 hc.2)
        exact .trans h1 (.cong f _ _ hlr)
      · simp at h
    · simp at h

theorem step_sound {facts : List (T × T)} (hf : FactsOk S E facts) {cur u : T} {st : CStep}
    (h : step S E facts cur st = some u) : Derives S E cur u := by
  unfold step at h
  split at h
  · simp at h
  · next e he =>
    split at h
    · next hc =>
      have hconds := condsOk_sound hf st.σ e.conds st.conds hc
      have hlr : Derives S E (e.lhs.subst st.σ) (e.rhs.subst st.σ) :=
        .inst e st.σ (List.mem_of_getElem? he) hconds
      split at h
      · next lt rt hr =>
        have hrr := redexes_sound hlr hr
        split at h
        · next sub hsub =>
          split at h
          · next heq =>
            simp only [Option.some.injEq] at h
            subst h
            simp only [Bool.and_eq_true, beq_iff_eq] at heq
            have hs : Derives S E sub (st.node.getD rt) :=
              .trans (canon_eq heq.1) (.trans hrr (canon_eq heq.2.symm))
            exact replace_derives hs st.path cur hsub
          · simp at h
        · simp at h
      · simp at h
    · simp at h

theorem run_sound {facts : List (T × T)} (hf : FactsOk S E facts) :
    ∀ (sts : List CStep) (t u : T), run S E facts t sts = some u → Derives S E t u
  | [], t, u, h => by simp [run] at h; subst h; exact .refl _
  | st :: sts, t, u, h => by
    simp only [run] at h
    split at h
    · next v hv => exact .trans (step_sound hf hv) (run_sound hf sts v u h)
    · simp at h

theorem buildFacts_sound :
    ∀ (cs : List CondCert) (facts out : List (T × T)), FactsOk S E facts →
      buildFacts S E facts cs = some out → FactsOk S E out
  | [], facts, out, hf, h => by simp [buildFacts] at h; subst h; exact hf
  | c :: cs, facts, out, hf, h => by
    simp only [buildFacts] at h
    split at h
    · next u hu =>
      split at h
      · next heq =>
        simp only [beq_iff_eq] at heq
        have hd : Derives S E c.lhs c.rhs := .trans (run_sound hf _ _ _ hu) (canon_eq heq)
        refine buildFacts_sound cs _ out ?_ h
        intro p hp
        simp only [List.mem_append, List.mem_singleton] at hp
        rcases hp with hp | rfl
        · exact hf p hp
        · exact hd
      · simp at h
    · simp at h

end

/-- Every certificate the checker accepts denotes a derivation of
    `start = result` from the equations together with the certificate's
    trusted equations. -/
theorem check_sound {S : Sig} {E : List Eqn} {c : Cert} (h : check S E c = true) :
    Derives S (E ++ c.trusted) c.start c.result := by
  unfold check at h
  split at h
  · next facts hfacts =>
    have hf := buildFacts_sound c.conds [] facts (fun p hp => by simp at hp) hfacts
    split at h
    · next u hu =>
      simp only [beq_iff_eq] at h
      exact .trans (run_sound hf _ _ _ hu) (canon_eq h)
    · simp at h
  · simp at h

end Obj3.Cert
