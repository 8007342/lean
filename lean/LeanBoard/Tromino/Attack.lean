import LeanBoard.Tromino.Link

/-!
# An attack on the L-tile theorem

Tests by Claude (Anthropic) against the definitions and the checker by Antigravity (Google). They look for lists of
tiles that should be refused, and for conditions that could be empty or missing. The report is
`research/lean/tromino-attack.md`.
-/

namespace LeanBoard.Tromino.Attack

/-! ## The definition -/

/-- Three L-shaped tiles on the 3 by 3 board without `(0, 0)`. Two of them contain `(1, 2)`. -/
def overlapping : Finset (Finset Square) :=
  {{(0, 1), (0, 2), (1, 2)}, {(1, 0), (2, 0), (2, 1)}, {(1, 1), (1, 2), (2, 2)}}

/-- They satisfy every condition but one: they overlap. This alone is enough for a refusal. -/
theorem only_overlap : (∀ B ∈ overlapping, IsLTromino B) ∧
    overlapping.biUnion id = (rect 3 3).erase (0, 0) ∧ ¬ IsTiling 3 3 (0, 0) overlapping := by
  refine ⟨?_, by decide, fun h => ?_⟩
  · intro B hB
    simp only [overlapping, Finset.mem_insert, Finset.mem_singleton] at hB
    rcases hB with rfl | rfl | rfl
    · exact ⟨0, 1, Or.inr (Or.inr (Or.inl rfl))⟩
    · exact ⟨1, 0, Or.inr (Or.inl rfl)⟩
    · exact ⟨1, 1, Or.inr (Or.inr (Or.inl rfl))⟩
  · exact not_tilable_of_not_three_dvd (mem_rect.2 (by decide)) (by decide) ⟨_, h⟩

/-- No tiles are a tiling only if there is nothing to cover. -/
theorem empty_iff (a b : ℕ) (hole : Square) : IsTiling a b hole ∅ ↔ (rect a b).erase hole = ∅ := by
  simp [IsTiling, eq_comm]

/-- If the missing square is not on the board, then nothing is missing: the whole 2 by 3 board is covered here. The
theorems exclude this case, because they speak of a square on the board. -/
theorem hole_outside : ∃ T, IsTiling 2 3 (9, 9) T := by
  obtain ⟨T, hT⟩ := tile_2x3
  exact ⟨T, isTiling_iff_on.2 (by rwa [Finset.erase_eq_of_notMem (by decide)])⟩

/-! ## The checker -/

/-- The checker refuses: a square left open, two tiles on one square, a tile over the edge, a tile on the missing
square. -/
theorem checker_refuses : checkTiling 4 4 (0, 0) [(0, 0, 0)] = false ∧
    checkTiling 3 3 (0, 0) [(0, 1, 2), (1, 0, 1), (1, 1, 2)] = false ∧
    checkTiling 2 2 (0, 0) [(0, 1, 1)] = false ∧ checkTiling 2 2 (0, 0) [(0, 0, 1)] = false := by decide

/-- The checker knows a square only by its number `row * width + column`. So it confuses the square `(0, 3)`, which is
not on the 2 by 2 board, with `(1, 1)`, and it says yes although there is no such tiling. So `isTiling_of_check`
needs its condition that the missing square is on the board. The condition is there. -/
theorem condition_needed :
    checkTiling 2 2 (0, 3) [(0, 0, 3)] = true ∧ ¬ ∃ T, IsTiling 2 2 (0, 3) T := by
  refine ⟨by decide, ?_⟩
  rintro ⟨T, hL, -, hd, hc⟩
  have h1 := Finset.card_biUnion hd
  rw [hc, show ((rect 2 2).erase (0, 3)).card = 4 by decide] at h1
  have h2 : ∑ B ∈ T, (id B).card = T.card * 3 := by
    rw [Finset.sum_congr rfl fun B hB => (isLTromino_card (hL B hB) : (id B).card = 3), Finset.sum_const, smul_eq_mul]
  omega

/-! ## The theorem -/

/-- The word "any" matters. The 5 by 5 board without a corner can be covered. Without `(2, 1)` it cannot. -/
theorem five_corner : (∃ T, IsTiling 5 5 (0, 0) T) ∧ ¬ ∃ T, IsTiling 5 5 (2, 1) T :=
  ⟨isTiling_of_check (ts := [(0, 1, 2), (0, 3, 2), (1, 0, 3), (1, 3, 1), (2, 1, 3), (3, 0, 1), (3, 2, 1), (3, 3, 2)])
    (by decide) (by decide +kernel), no_tiling_five_by_ge_two (by norm_num)⟩

/-- If `m · n` does not leave the remainder 1, then no missing square works. -/
theorem never {m n : ℕ} (h : m * n % 3 ≠ 1) {hole : Square} (hh : hole ∈ rect m n) :
    ¬ ∃ T, IsTiling m n hole T := by
  refine not_tilable_of_not_three_dvd hh fun hd => ?_
  have := Nat.mul_pos (Nat.zero_lt_of_lt (mem_rect.1 hh).1) (Nat.zero_lt_of_lt (mem_rect.1 hh).2)
  omega

/-- The condition `2 ≤ m` is needed: on a board with one row and four columns the other three conditions hold, and
no tile fits. -/
theorem one_row : (1 * 4 % 3 = 1 ∧ (1 = 2 → 4 = 2) ∧ 1 ≠ 5) ∧ ¬ ∃ T, IsTiling 1 4 (0, 0) T := by
  refine ⟨by decide, ?_⟩
  rintro ⟨T, hT⟩
  obtain ⟨hL, hsub, hu⟩ := isTiling_iff_existsUnique.1 hT
  obtain ⟨B, ⟨hB, -⟩, -⟩ := hu 0 (by norm_num) 1 (by norm_num) (by decide)
  obtain ⟨r, c, h | h | h | h⟩ := hL B hB
  · have := (hsub B hB (r + 1, c) (by simp [h])).1; omega
  · have := (hsub B hB (r + 1, c) (by simp [h])).1; omega
  · have := (hsub B hB (r + 1, c + 1) (by simp [h])).1; omega
  · have := (hsub B hB (r + 1, c) (by simp [h])).1; omega

end LeanBoard.Tromino.Attack
