import LeanBoard.Defs.NPComplete
import LeanBoard.PNP.Composition

/-!
# Easy facts about NP-hard and NP-complete problems

They follow from the definitions, because two reductions in a row are a reduction.
-/

namespace ComplexityClasses

/-- If an NP-hard problem reduces to `C`, then `C` is NP-hard. This is how most problems are shown to be hard. -/
theorem NPHard.of_reduces {B C : DecisionProblem} (hB : NPHard B) (hBC : PolyTimeManyOneReduces B C) : NPHard C :=
  fun A hA => (hB A hA).trans hBC

/-- If an NP-complete problem reduces to a problem `C` in NP, then `C` is NP-complete. -/
theorem NPComplete.of_reduces {B C : DecisionProblem} (hB : NPComplete B) (hBC : PolyTimeManyOneReduces B C)
    (hC : C ∈ NP) : NPComplete C :=
  ⟨hC, hB.2.of_reduces hBC⟩

/-- Two NP-complete problems reduce to each other. -/
theorem NPComplete.reduces {B C : DecisionProblem} (hB : NPComplete B) (hC : NPComplete C) :
    PolyTimeManyOneReduces B C ∧ PolyTimeManyOneReduces C B :=
  ⟨hC.2 B hB.1, hB.2 C hC.1⟩

/-- For a problem in NP, to be NP-hard is the same as this: some NP-complete problem reduces to it. -/
theorem npComplete_iff_exists_reduces {C : DecisionProblem} (hC : C ∈ NP) :
    NPComplete C ↔ ∃ B, NPComplete B ∧ PolyTimeManyOneReduces B C :=
  ⟨fun h => ⟨C, h, .refl C⟩, fun ⟨_, hB, hBC⟩ => hB.of_reduces hBC hC⟩

end ComplexityClasses
