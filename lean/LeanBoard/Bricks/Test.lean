import LeanBoard.Bricks.Boxes

/-!
# Tests for bricks in boxes

* `six_cube`: bricks of 1 by 2 by 4 do not fill the 6 by 6 by 6 cube, although the volume fits.
* `one_two_three`: bricks of 1 by 2 by 3 fill the box 1 by 5 by 6, which is not a multiple.
* `brick_volume`: a brick has as many cells as the product of its sides says, whichever way it is turned.
* `harmonic_iff_chain`: "of any two sides, one divides the other" says the same as "the sides, in some order, divide
  each other in a chain".
* `empty_box`, `zero_side`: the condition that all sides are positive is needed.
* `one_brick`, `sticks_out`: a brick fills itself, and it does not fill a smaller box.
-/

open Bricks

namespace LeanBoard.Bricks.Test

variable {n : ℕ}

theorem six_cube : ¬ Fills ![1, 2, 4] ![6, 6, 6] ∧ 1 * 2 * 4 ∣ 6 * 6 * 6 := by
  refine ⟨fun h => ?_, by decide⟩
  obtain ⟨σ, hσ⟩ := multiple_of_fills (by decide) (by decide) (by unfold Harmonic; decide) h
  revert σ
  decide

theorem one_two_three : Fills ![1, 2, 3] ![1, 5, 6] ∧ ¬ IsMultiple ![1, 2, 3] ![1, 5, 6] ∧ ¬ Harmonic ![1, 2, 3] := by
  have e : special ![1, 2, 3] 1 2 = ![1, 5, 6] := by decide
  exact ⟨e ▸ special_fills (by decide) (by decide), e ▸ special_not_multiple (by decide) (by decide),
    fun h => by have := h 1 2; revert this; decide⟩

theorem brick_volume {a : Fin n → ℕ} {B : Finset (Fin n → ℕ)} (h : IsBrick a B) : B.card = ∏ i, a i := by
  obtain ⟨σ, p, rfl⟩ := isBrick_iff.1 h
  rw [cells, Fintype.card_piFinset]
  simp only [Nat.card_Ico, Nat.add_sub_cancel_left, Function.comp]
  exact Equiv.prod_comp σ a

theorem harmonic_iff_chain {a : Fin n → ℕ} (ha : ∀ i, 0 < a i) :
    Harmonic a ↔ ∃ σ : Equiv.Perm (Fin n), ∀ i j, i ≤ j → a (σ i) ∣ a (σ j) := by
  constructor
  · intro h
    refine ⟨Tuple.sort a, fun i j hij => (h _ _).elim id fun h' => ?_⟩
    have h1 : a (Tuple.sort a i) ≤ a (Tuple.sort a j) := Tuple.monotone_sort a hij
    rw [Nat.le_antisymm h1 (Nat.le_of_dvd (ha _) h')]
  · rintro ⟨σ, h⟩ i j
    have h1 := h (σ.symm i) (σ.symm j)
    have h2 := h (σ.symm j) (σ.symm i)
    simp only [Equiv.apply_symm_apply] at h1 h2
    exact (le_total (σ.symm i) (σ.symm j)).imp h1 h2

/-- A box with a side 0 has no cells. It is "filled" by no bricks at all, and need not be a multiple. -/
theorem empty_box : Fills ![2, 2] ![0, 1] ∧ ¬ IsMultiple ![2, 2] ![0, 1] := by
  refine ⟨⟨∅, by simp, by simp, fun x hx => absurd (hx 0) (by simp)⟩, ?_⟩
  unfold IsMultiple
  decide

/-- A brick with a side 0 has no cells, so it fills no box with cells. If a side 0 were allowed, then the brick 0, 2, 3
would break the theorem: it is not harmonic, but every box that it fills is a multiple, because there is no such box. -/
theorem zero_side : ¬ Harmonic ![0, 2, 3] ∧ ∀ A : Fin 3 → ℕ, (∀ i, 0 < A i) → ¬ Fills ![0, 2, 3] A := by
  refine ⟨by unfold Harmonic; decide, ?_⟩
  rintro A hA ⟨T, h1, -, h3⟩
  obtain ⟨B, ⟨hB, hx⟩, -⟩ := h3 (fun _ => 0) hA
  have h4 := brick_volume (h1 B hB)
  rw [show ∏ i, (![0, 2, 3] : Fin 3 → ℕ) i = 0 by decide, Finset.card_eq_zero] at h4
  rw [h4] at hx
  exact absurd hx (Finset.notMem_empty _)

theorem one_brick {a : Fin n → ℕ} (ha : ∀ i, 0 < a i) : Fills a a := fills_of_multiple ha ⟨1, fun _ => dvd_refl _⟩

theorem sticks_out : ¬ Fills ![2] ![1] := fun h => by
  obtain ⟨σ, hσ⟩ := multiple_of_fills (by decide) (by decide) (by unfold Harmonic; decide) h
  revert σ
  decide

end LeanBoard.Bricks.Test
