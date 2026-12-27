import LeanBoard.LightsOut.Grids

/-!
# Tests for Lights Out (Sutner's Theorem and `3 × 3`, `4 × 4`, `5 × 5` Grids)

* Small graphs: `K₀`, `K₁`, and singular `P₂` (all-ones solvable, single light unsolvable).
* `3 × 3`: unique all-ones solution, wrong press rejected, all `512` positions solvable.
* `4 × 4`: explicit all-ones solution, unsolvable single light `(0, 1)`, exact count `4096`.
* `5 × 5`: explicit all-ones solution, unsolvable single light `(0, 1)`, exact count `8388608`.
* Hostile guard check: dropping the diagonal `1` (`M v v = 0`) breaks Sutner's theorem on a
  1-vertex matrix.
-/

namespace LeanBoard.LightsOut.Test

open SimpleGraph Matrix
open scoped Classical

theorem test_empty : CanSwitchOff (⊥ : SimpleGraph Empty) (allOnes Empty) :=
  sutner_all_ones _

theorem test_unit : CanSwitchOff (⊥ : SimpleGraph Unit) (allOnes Unit) :=
  sutner_all_ones _

theorem test_p2_all_ones : CanSwitchOff (⊤ : SimpleGraph (Fin 2)) (allOnes (Fin 2)) :=
  sutner_all_ones _

theorem test_p2_single_unsolvable :
    ¬ CanSwitchOff (⊤ : SimpleGraph (Fin 2)) (Pi.single 0 1) := by
  rw [canSwitchOff_iff_orthogonal_quiet]
  intro h
  have hQ : IsQuiet (⊤ : SimpleGraph (Fin 2)) Finset.univ := by
    intro v; fin_cases v <;> decide
  have hev := h Finset.univ hQ
  revert hev; decide

theorem test_3x3_wrong_press :
    applyPresses (gridGraph 3 3) (allOnes _) ∅ ≠ 0 := by
  intro h
  have := congrFun h (0, 0)
  simp [applyPresses, allOnes] at this

theorem test_3x3_unique :
    ∀ P, applyPresses (gridGraph 3 3) (allOnes _) P = 0 ↔ P = maskToFinset 3 341 :=
  unique_all_ones_3x3

theorem test_3x3_count :
    Fintype.card { b : Fin 3 × Fin 3 → ZMod 2 // CanSwitchOff (gridGraph 3 3) b } = 512 :=
  card_solvable_3x3

theorem test_4x4_all_ones :
    applyPresses (gridGraph 4 4) (allOnes _) (maskToFinset 4 3999) = 0 :=
  all_ones_4x4_sol

theorem test_4x4_single_fail :
    ¬ CanSwitchOff (gridGraph 4 4) (Pi.single (0, 1) 1) :=
  unsolvable_single_4x4

theorem test_4x4_count :
    Fintype.card { b : Fin 4 × Fin 4 → ZMod 2 // CanSwitchOff (gridGraph 4 4) b } = 4096 :=
  card_solvable_4x4

theorem test_5x5_all_ones :
    applyPresses (gridGraph 5 5) (allOnes _) (maskToFinset 5 4059606) = 0 :=
  all_ones_5x5_sol

theorem test_5x5_single_fail :
    ¬ CanSwitchOff (gridGraph 5 5) (Pi.single (0, 1) 1) :=
  unsolvable_single_5x5

theorem test_5x5_count :
    Fintype.card { b : Fin 5 × Fin 5 → ZMod 2 // CanSwitchOff (gridGraph 5 5) b } = 8388608 :=
  card_solvable_5x5

theorem hostile_loop_fails :
    ¬ ∃ x : Unit → ZMod 2, (0 : Matrix Unit Unit (ZMod 2)) *ᵥ x = allOnes Unit := by
  rintro ⟨x, hx⟩
  have := congrFun hx ()
  simp [allOnes] at this

end LeanBoard.LightsOut.Test
