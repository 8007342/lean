import Mathlib.Computability.Encoding
import Mathlib.Computability.TuringMachine.Computable

/-!
# Draft P and NP definitions

These are draft definitions over binary-string decision problems, following the
formal-conjectures model and the polynomial-time TM2 interface in Mathlib.
The complexity conjecture is not stated here. The small languages and verifier
below illustrate the data model; polynomial-time membership witnesses remain open.

Open witness goals (not asserted as theorems here):
- `emptyLanguage_mem_P`: give the constant-zero decider a TM2 witness.
- `universalLanguage_mem_NP`: give the always-accept verifier a TM2 witness.
- `P_subset_NP`: build a verifier from an arbitrary polynomial-time decider.
-/

namespace ComplexityTheoryDraft

abbrev DecisionProblem := List Bool → Bool
abbrev DecisionClass := Set DecisionProblem

/-- Polynomial-time computation of a bit-valued function on binary strings. -/
def IsPolyTime (f : DecisionProblem) : Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime
    (Computability.encodingList Bool).encode
    Computability.encodingBoolBool.encode
    f)

/-- Polynomial-time computation of a verifier on an input-certificate pair. -/
def IsPolyTimeVerifier (R : (List Bool × List Bool) → Bool) : Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime
    (Computability.encodingProd
      (Computability.encodingList Bool) (Computability.encodingList Bool)).encode
    Computability.encodingBoolBool.encode
    R)

/-- P: binary languages decidable by a deterministic polynomial-time TM2 machine. -/
def P : DecisionClass := { L | IsPolyTime L }

/-- NP: polynomially bounded binary certificates checked by a polynomial-time verifier. -/
def NP : DecisionClass :=
  { L | ∃ p : Polynomial ℕ, ∃ R : (List Bool × List Bool) → Bool,
      IsPolyTimeVerifier R ∧
      ∀ x, L x = true ↔
        ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) = true }

/-- Polynomial-time many-one reducibility on binary decision problems. -/
def IsPolyTimeStringFunction (f : List Bool → List Bool) : Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime
    (Computability.encodingList Bool).encode
    (Computability.encodingList Bool).encode
    f)

def PolyTimeManyOneReduces (A B : DecisionProblem) : Prop :=
  ∃ f : List Bool → List Bool,
    IsPolyTimeStringFunction f ∧
    ∀ x, A x = true ↔ B (f x) = true

def emptyLanguage : DecisionProblem := fun _ => false
def universalLanguage : DecisionProblem := fun _ => true

def alwaysAcceptVerifier : (List Bool × List Bool) → Bool := fun _ => true

example : ∀ x, emptyLanguage x = false := by
  intro x
  rfl

example : ∀ x, universalLanguage x = true := by
  intro x
  rfl

example : ∀ x w, alwaysAcceptVerifier (x, w) = true := by
  intro x w
  rfl

end ComplexityTheoryDraft
