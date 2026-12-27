import LeanBoard.PNP.Composition

/-!
# Tests of the composition of two machines

Small cases that must come out right: the empty word, a word whose order would show a mistake in the handoff, the two
trivial problems, and the identity reduction. The last tests show that the reduction is a real condition.
-/

namespace ComplexityClasses

open Turing

/-- The joined machine that copies its input and copies it again. -/
def copyTwice : FinTM2 := joinTM (idComputer Bool) (idComputer Bool) (Equiv.refl Bool) (Equiv.refl Bool)

/-- The empty word: one step for each machine and two for the handoff. -/
example : Nonempty (TM2OutputsInTime copyTwice [] (some []) 4) :=
  ⟨join_outputsInTime (F := idComputer Bool) (G := idComputer Bool) (Equiv.refl Bool) (Equiv.refl Bool)
    (x := []) (w := []) (y := []) (m₁ := 1) (m₂ := 1) ⟨⟨1, rfl⟩, le_rfl⟩ ⟨⟨1, rfl⟩, le_rfl⟩⟩

/-- The order of the word survives the handoff, in the promised number of steps: 1 + (2 * 3 + 2) + 1. -/
example : ((flip bind copyTwice.step)^[10] (some (initList copyTwice [true, false, false]))).map
    (fun c => (c.l.isSome, c.stk copyTwice.k₁)) = some (false, [true, false, false]) := rfl

/-- One step earlier the machine has not stopped, so the count is exact here. -/
example : ((flip bind copyTwice.step)^[9] (some (initList copyTwice [true, false, false]))).map (fun c => c.l.isSome) =
    some true := rfl

/-- The identity reduction gives back what one has. -/
example {A : DecisionProblem} (hA : A ∈ P) : A ∈ P := P_of_reduces_to_P (PolyTimeManyOneReduces.refl A) hA

/-- Only the problem without a "yes" reduces to the problem without a "yes". -/
theorem reduces_to_never_iff (A : DecisionProblem) :
    PolyTimeManyOneReduces A (fun _ => false) ↔ A = fun _ => false := by
  constructor
  · rintro ⟨f, -, h⟩
    funext x
    simpa using h x
  · rintro rfl
    exact PolyTimeManyOneReduces.refl _

/-- So the relation does not hold between all problems. -/
example : ¬ PolyTimeManyOneReduces (fun _ => true) (fun _ => false) := fun h =>
  absurd (congrFun ((reduces_to_never_iff _).mp h) []) (by simp)

/-- The theorem read the other way: a problem outside P has no reduction to a problem in P. -/
example {A B : DecisionProblem} (hA : A ∉ P) (hB : B ∈ P) : ¬ PolyTimeManyOneReduces A B := fun h =>
  hA (P_of_reduces_to_P h hB)

end ComplexityClasses
