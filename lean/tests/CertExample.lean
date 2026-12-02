/-
  A hand-made certificate, and the same certificate tampered with.
  Run with `lake env lean tests/CertExample.lean`.
-/
import Obj3.Cert.Logic
open Obj3.Cert

def a : T := .app "a" []
def zero : T := .app "0" []
def plus (x y : T) : T := .app "+" [x, y]

/-- `+` is associative and commutative; one equation `X + 0 = X`. -/
def S : Sig := { assoc := (· == "+"), comm := (· == "+") }
def E : List Eqn := [{ lhs := plus (.var "X") zero, rhs := .var "X" }]

/-- `0 + (a + 0) ⟶ 0 + a ⟶ a`: the second step uses commutativity. -/
def good : Cert :=
  { start := plus zero (plus a zero), result := a,
    steps := [{ rule := 0, σ := [("X", a)], path := [1] },
              { rule := 0, σ := [("X", a)], path := [] }] }

/-- Claims the result is `0`. -/
def bad : Cert := { good with result := zero }

#guard check S E good
#guard !check S E bad

/-- What acceptance means: `check_sound` turns it into a derivation. -/
example (h : check S E good = true) : Derives S E (plus zero (plus a zero)) a := by
  simpa [good] using check_sound h
