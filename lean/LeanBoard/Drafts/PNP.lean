import LeanBoard.Defs.PNP

/-!
# Draft: polynomial-time reductions

P, NP and the proof that P is contained in NP have moved to `LeanBoard/Defs/PNP.lean` and `LeanBoard/PNP/`. What is left here
is the definition of a reduction, which no theorem uses yet.
-/

namespace ComplexityClasses

/-- One machine computes `f` in polynomial time, from strings of bits to strings of bits. -/
def IsPolyTimeStringFunction (f : List Bool → List Bool) : Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime
    (Computability.encodingList Bool).encode
    (Computability.encodingList Bool).encode
    f)

/-- Polynomial-time many-one reducibility on binary decision problems. -/
def PolyTimeManyOneReduces (A B : DecisionProblem) : Prop :=
  ∃ f : List Bool → List Bool,
    IsPolyTimeStringFunction f ∧
    ∀ x, A x = true ↔ B (f x) = true

end ComplexityClasses
