import LeanBoard.PNP.CompositionTest
import LeanBoard.PNP.Test
import LeanBoard.Proofs.NPCompleteFast

/-!
# Why "NP-complete" is needed

The theorem `np_complete_fast` speaks about NP-complete problems. Here is a problem that is not one: `emptyLanguage`,
the problem that always says no. It is in P and in NP, so it has a fast answer. But no problem with a yes reduces to
it. So for this problem the second and the third part are false, and from its fast answer nothing follows about NP.
-/

namespace ComplexityClasses

/-- The problem that always says no is in P, and so in NP. -/
example : emptyLanguage ∈ P ∧ emptyLanguage ∈ NP := ⟨emptyLanguage_mem_P, p_in_np emptyLanguage_mem_P⟩

/-- The problem that always says yes does not reduce to it: a yes would have to become a no. -/
theorem universal_not_reduces_empty : ¬ PolyTimeManyOneReduces universalLanguage emptyLanguage := fun ⟨_, _, h⟩ =>
  absurd ((h []).mp rfl) Bool.false_ne_true

/-- So the problem that always says no is not NP-hard: the problem that always says yes is in NP. -/
theorem emptyLanguage_not_npHard : ¬ NPHard emptyLanguage := fun h =>
  universal_not_reduces_empty (h universalLanguage universalLanguage_mem_NP)

theorem emptyLanguage_not_npComplete : ¬ NPComplete emptyLanguage := fun h => emptyLanguage_not_npHard h.2

/-- The first part, said of this problem, is no more and no less than "P and NP are equal", because its left side is
true. So the theorem without its condition would settle that question. It does not. -/
example : (emptyLanguage ∈ P ↔ P = NP) ↔ P = NP :=
  ⟨fun h => h.mp emptyLanguage_mem_P, fun h => iff_of_true emptyLanguage_mem_P h⟩

/-- The second part is false for this problem. -/
example : ¬ ∀ A, A ∈ NP ↔ PolyTimeManyOneReduces A emptyLanguage := fun h =>
  universal_not_reduces_empty ((h _).mp universalLanguage_mem_NP)

/-- The third part is false for this problem: it reduces to itself and is in NP, but it is not NP-complete. -/
example : ¬ ∀ C ∈ NP, PolyTimeManyOneReduces emptyLanguage C → NPComplete C := fun h =>
  emptyLanguage_not_npComplete (h _ (p_in_np emptyLanguage_mem_P) (.refl _))

/-- For "a fast answer to `B` gives one to all of NP" it is enough that `B` is NP-hard. `B` need not be in NP. -/
example {B : DecisionProblem} (hB : NPHard B) (hP : B ∈ P) : P = NP :=
  p_in_np.antisymm fun A hA => P_of_reduces_to_P (hB A hA) hP

/-- The first part read the other way: if P and NP differ, no NP-complete problem has a fast answer. -/
example {B : DecisionProblem} (hB : NPComplete B) (h : P ≠ NP) : B ∉ P := fun hP => h ((np_complete_fast hB).1.mp hP)

end ComplexityClasses
