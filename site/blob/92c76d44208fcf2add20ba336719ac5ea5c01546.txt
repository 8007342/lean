import LeanBoard.PNP.ClosureNP
import LeanBoard.PNP.Hardness

/-!
# NP-complete problems and the closure of NP

Facts that need both the closure of NP under reductions and the definition of NP-complete. They stand apart from
`ClosureNP.lean`, so that the proof there rests on nothing about NP-complete problems.
-/

namespace ComplexityClasses

/-- When `B` is NP-complete, the problems in NP are exactly those that reduce to `B`. -/
theorem NPComplete.mem_NP_iff {A B : DecisionProblem} (hB : NPComplete B) : A ∈ NP ↔ PolyTimeManyOneReduces A B :=
  ⟨hB.2 A, fun h => NP_of_reduces_to_NP h hB.1⟩

/-- Two problems that reduce to each other are NP-complete together. -/
theorem npComplete_congr {B C : DecisionProblem} (hBC : PolyTimeManyOneReduces B C)
    (hCB : PolyTimeManyOneReduces C B) : NPComplete B ↔ NPComplete C :=
  ⟨fun h => h.of_reduces hBC (NP_of_reduces_to_NP hCB h.1), fun h => h.of_reduces hCB (NP_of_reduces_to_NP hBC h.1)⟩

end ComplexityClasses
