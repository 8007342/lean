import LeanBoard.Tromino.Tiling

/-!
# Tests for Golomb's L-Tromino Tiling

* `n_zero`: `1 × 1` minus `(0, 0)` is tiled by `∅`.
* `board_2x2_explicit`: explicit 1-tile tiling of `2 × 2` minus `(0, 1)`.
* `board_4x4_explicit`: explicit 5-tile tiling of `4 × 4` minus `(1, 2)`.
* `board_3x3_impossible`: no `3 × 3` board minus any square can be tiled (`3 ∤ 8`).
* `straight_bar_not_ltromino`: a `1 × 3` straight bar is not an L-tromino.
* `overlap_rejected`: two overlapping L-trominoes fail `IsTiling`.
* `out_of_bounds_rejected`: an L-tromino sticking outside the board fails `IsTiling`.
-/

namespace LeanBoard.Tromino.Test

theorem n_zero : IsTiling 1 1 (0, 0) ∅ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro B hB; exact absurd hB (Finset.notMem_empty B)
  · intro B hB; exact absurd hB (Finset.notMem_empty B)
  · intro B hB; exact absurd hB (Finset.notMem_empty B)
  · ext ⟨x, y⟩
    simp only [Finset.biUnion_empty, Finset.notMem_empty, Finset.mem_erase, mem_rect,
      ne_eq, Prod.mk.injEq, not_and_or, false_iff]
    omega

/-- Explicit 1-tile tiling of the `2 × 2` board missing `(0, 1)`. -/
def tiles2x2 : Finset (Finset Square) :=
  {{(0, 0), (1, 0), (1, 1)}}

theorem board_2x2_explicit : IsTiling 2 2 (0, 1) tiles2x2 := by
  rw [isTiling_iff_on]
  refine ⟨?_, ?_, ?_⟩
  · intro B hB
    simp only [tiles2x2, Finset.mem_singleton] at hB
    subst hB
    exact ⟨0, 0, Or.inr (Or.inl rfl)⟩
  · intro B₁ h₁ B₂ h₂ hne
    rw [Finset.mem_coe] at h₁ h₂
    simp only [tiles2x2, Finset.mem_singleton] at h₁ h₂
    exact absurd (h₁.trans h₂.symm) hne
  · decide

/-- Explicit 5-tile tiling of the `4 × 4` board missing `(1, 2)`:
* Top-left `2 × 2` (missing inner corner `(1, 1)`): `{(0,0), (0,1), (1,0)}`
* Top-right `2 × 2` (missing hole `(1, 2)`): `{(0,2), (0,3), (1,3)}`
* Bottom-left `2 × 2` (missing inner corner `(2, 1)`): `{(2,0), (3,0), (3,1)}`
* Bottom-right `2 × 2` (missing inner corner `(2, 2)`): `{(2,3), (3,2), (3,3)}`
* Center bridge (covering `(1, 1), (2, 1), (2, 2)`): `{(1,1), (2,1), (2,2)}`
-/
def tiles4x4 : Finset (Finset Square) :=
  { {(0, 0), (0, 1), (1, 0)},
    {(0, 2), (0, 3), (1, 3)},
    {(2, 0), (3, 0), (3, 1)},
    {(2, 3), (3, 2), (3, 3)},
    {(1, 1), (2, 1), (2, 2)} }

theorem board_4x4_explicit : IsTiling 4 4 (1, 2) tiles4x4 := by
  rw [isTiling_iff_on]
  refine ⟨?_, ?_, ?_⟩
  · intro B hB
    simp only [tiles4x4, Finset.mem_insert, Finset.mem_singleton] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, 0, Or.inr (Or.inr (Or.inr rfl))⟩
    · exact ⟨0, 2, Or.inr (Or.inr (Or.inl rfl))⟩
    · exact ⟨2, 0, Or.inr (Or.inl rfl)⟩
    · exact ⟨2, 2, Or.inl rfl⟩
    · exact ⟨1, 1, Or.inr (Or.inl rfl)⟩
  · intro B₁ h₁ B₂ h₂ hne
    change Disjoint B₁ B₂
    rw [Finset.mem_coe] at h₁ h₂
    simp only [tiles4x4, Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
    rcases h₁ with rfl | rfl | rfl | rfl | rfl <;>
      rcases h₂ with rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hne | decide
  · decide

/-- Concrete failing board: no `3 × 3` board with any single square removed is tileable. -/
theorem board_3x3_impossible {hole : Square} (hh : hole ∈ rect 3 3) :
    ¬ ∃ T, IsTiling 3 3 hole T :=
  not_tilable_of_not_three_dvd hh (by decide)

/-- A straight `1 × 3` bar is not an L-tromino. -/
theorem straight_bar_not_ltromino : ¬ IsLTromino {(0, 0), (0, 1), (0, 2)} := by
  rintro ⟨r, c, h | h | h | h⟩
  · have h1 : (0, 0) ∈ ({(r, c + 1), (r + 1, c), (r + 1, c + 1)} : Finset Square) := by
      rw [← h]; simp
    have h2 : (0, 2) ∈ ({(r, c + 1), (r + 1, c), (r + 1, c + 1)} : Finset Square) := by
      rw [← h]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1 h2; omega
  · have h1 : (0, 2) ∈ ({(r, c), (r + 1, c), (r + 1, c + 1)} : Finset Square) := by
      rw [← h]; simp
    have h2 : (0, 0) ∈ ({(r, c), (r + 1, c), (r + 1, c + 1)} : Finset Square) := by
      rw [← h]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1 h2; omega
  · have h1 : (0, 2) ∈ ({(r, c), (r, c + 1), (r + 1, c + 1)} : Finset Square) := by
      rw [← h]; simp
    have h2 : (0, 0) ∈ ({(r, c), (r, c + 1), (r + 1, c + 1)} : Finset Square) := by
      rw [← h]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1 h2; omega
  · have h1 : (0, 2) ∈ ({(r, c), (r, c + 1), (r + 1, c)} : Finset Square) := by
      rw [← h]; simp
    have h2 : (0, 0) ∈ ({(r, c), (r, c + 1), (r + 1, c)} : Finset Square) := by
      rw [← h]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1 h2; omega

/-- Overlapping L-trominoes are rejected by `IsTiling`. -/
theorem overlap_rejected :
    ¬ IsTiling 2 2 (0, 1) { {(0, 0), (1, 0), (1, 1)}, {(0, 0), (0, 1), (1, 0)} } := by
  rintro ⟨_, _, hpd, _⟩
  let A : Finset Square := {(0, 0), (1, 0), (1, 1)}
  let B : Finset Square := {(0, 0), (0, 1), (1, 0)}
  have hdisj := hpd (x := A) (by simp [A]) (y := B) (by simp [B]) (by decide)
  exact Finset.disjoint_left.1 hdisj (by simp [A] : (0, 0) ∈ A) (by simp [B])

/-- Out-of-bounds L-trominoes are rejected by `IsTiling`. -/
theorem out_of_bounds_rejected :
    ¬ IsTiling 2 2 (0, 0) { {(0, 1), (1, 1), (1, 2)} } := by
  rintro ⟨_, hsub, _, _⟩
  have hmem := hsub {(0, 1), (1, 1), (1, 2)} (by simp) (1, 2) (by simp)
  have hrect := (Finset.mem_erase.1 hmem).2
  have := (mem_rect.1 hrect).2
  omega

end LeanBoard.Tromino.Test
