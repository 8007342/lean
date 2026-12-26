import Mathlib

namespace LeanBoard.FermatEra.Five.Units

mutual
  def a : ℕ → ℤ
    | 0 => 1
    | k + 1 => 2 * a k + 5 * b k
  def b : ℕ → ℤ
    | 0 => 0
    | k + 1 => a k + 2 * b k
end

theorem norm_ab (k : ℕ) :
    a k ^ 2 - 5 * b k ^ 2 = 1 ∨ a k ^ 2 - 5 * b k ^ 2 = -1 := by
  induction k with
  | zero => left; simp [a, b]
  | succ k ih =>
    simp only [a, b]
    rw [show (2 * a k + 5 * b k) ^ 2 - 5 * (a k + 2 * b k) ^ 2 =
        -(a k ^ 2 - 5 * b k ^ 2) by ring]
    rcases ih with h | h
    · right; linarith
    · left; linarith

theorem step_norm (x y : ℤ) (hx : 0 ≤ x) (hy : 2 ≤ y)
    (h : x ^ 2 - 5 * y ^ 2 = 1 ∨ x ^ 2 - 5 * y ^ 2 = -1) :
    0 < x - 2 * y ∧ x - 2 * y < y ∧
      (5 * y - 2 * x) ^ 2 - 5 * (x - 2 * y) ^ 2 = -(x ^ 2 - 5 * y ^ 2) := by
  have h4 : 4 ≤ y ^ 2 := by
    have t : 0 ≤ (y - 2) * (y + 2) := mul_nonneg (by omega) (by omega)
    rw [show (y - 2) * (y + 2) = y ^ 2 - 4 by ring] at t
    omega
  refine ⟨?_, ?_, by ring⟩
  · apply lt_of_not_ge
    intro he
    have hh : 0 ≤ (2 * y - x) * (2 * y + x) := mul_nonneg (by omega) (by omega)
    rcases h with h | h <;> linarith only [hh, h4, h]
  · apply lt_of_not_ge
    intro he
    have hh : 0 ≤ (x - 3 * y) * (x + 3 * y) := mul_nonneg (by omega) (by omega)
    rcases h with h | h <;> linarith only [hh, h4, h]

theorem classify_nat_aux (Y : ℕ) : ∀ X : ℕ,
    ((X : ℤ) ^ 2 - 5 * (Y : ℤ) ^ 2 = 1 ∨ (X : ℤ) ^ 2 - 5 * (Y : ℤ) ^ 2 = -1) →
    ∃ k : ℕ, (X : ℤ) = a k ∧ (Y : ℤ) = b k := by
  induction Y using Nat.strong_induction_on with
  | ind Y ih =>
    intro X h
    rcases h with h | h
    · by_cases hY2 : Y < 2
      · have hY0or1 : Y = 0 ∨ Y = 1 := by omega
        rcases hY0or1 with rfl | rfl
        · refine ⟨0, ?_, ?_⟩
          · norm_num [a, b] at h ⊢
            rcases h with h | h <;> omega
          · norm_num [a, b]
        · refine ⟨1, ?_, ?_⟩
          · norm_num [a, b] at h ⊢
            have hxle : (X : ℤ) ≤ 2 := by nlinarith [sq_nonneg ((X : ℤ) - 3)]
            have ht : 0 ≤ (X : ℤ) * (2 - (X : ℤ)) := mul_nonneg (by omega) (by omega)
            nlinarith
          · norm_num [a, b]
      · have hYge : 2 ≤ Y := by omega
        obtain ⟨hy_pos, hy_lt, hnorm⟩ := step_norm (X : ℤ) (Y : ℤ) (by omega) (by omega) (Or.inl h)
        have hYsq : 4 ≤ (Y : ℤ) ^ 2 := by
          have t : 0 ≤ ((Y : ℤ) - 2) * ((Y : ℤ) + 2) := mul_nonneg (by omega) (by omega)
          rw [show ((Y : ℤ) - 2) * ((Y : ℤ) + 2) = (Y : ℤ) ^ 2 - 4 by ring] at t
          omega
        have hprod : 0 < (5 * (Y : ℤ) - 2 * (X : ℤ)) * (5 * (Y : ℤ) + 2 * (X : ℤ)) := by
          rw [show (5 * (Y : ℤ) - 2 * (X : ℤ)) * (5 * (Y : ℤ) + 2 * (X : ℤ)) =
              5 * (Y : ℤ) ^ 2 - 4 * ((X : ℤ) ^ 2 - 5 * (Y : ℤ) ^ 2) by ring]
          nlinarith
        have hsum : 0 < 5 * (Y : ℤ) + 2 * (X : ℤ) := by omega
        have hx'pos : 0 < 5 * (Y : ℤ) - 2 * (X : ℤ) := by
          by_contra he
          have hh : 0 ≤ (2 * (X : ℤ) - 5 * (Y : ℤ)) * (5 * (Y : ℤ) + 2 * (X : ℤ)) :=
            mul_nonneg (by omega) (by omega)
          nlinarith
        let X' : ℕ := 5 * Y - 2 * X
        let Y' : ℕ := X - 2 * Y
        have hX'cast : (X' : ℤ) = 5 * (Y : ℤ) - 2 * (X : ℤ) := by dsimp [X']; omega
        have hY'cast : (Y' : ℤ) = (X : ℤ) - 2 * (Y : ℤ) := by dsimp [Y']; omega
        have hY'lt : Y' < Y := by omega
        have hnorm' : (X' : ℤ) ^ 2 - 5 * (Y' : ℤ) ^ 2 = 1 ∨
            (X' : ℤ) ^ 2 - 5 * (Y' : ℤ) ^ 2 = -1 := by
          rw [hX'cast, hY'cast, hnorm, h]
          right; ring
        obtain ⟨k, hXk, hYk⟩ := ih Y' hY'lt X' hnorm'
        refine ⟨k + 1, ?_, ?_⟩
        · simp only [a]
          linarith
        · simp only [b]
          linarith
    · by_cases hY2 : Y < 2
      · have hY0or1 : Y = 0 ∨ Y = 1 := by omega
        rcases hY0or1 with rfl | rfl
        · norm_num at h
          nlinarith [sq_nonneg (X : ℤ)]
        · refine ⟨1, ?_, ?_⟩
          · norm_num [a, b] at h ⊢
            nlinarith [sq_nonneg ((X : ℤ) - 2)]
          · norm_num [a, b]
      · have hYge : 2 ≤ Y := by omega
        obtain ⟨hy_pos, hy_lt, hnorm⟩ := step_norm (X : ℤ) (Y : ℤ) (by omega) (by omega) (Or.inr h)
        have hYsq : 4 ≤ (Y : ℤ) ^ 2 := by
          have t : 0 ≤ ((Y : ℤ) - 2) * ((Y : ℤ) + 2) := mul_nonneg (by omega) (by omega)
          rw [show ((Y : ℤ) - 2) * ((Y : ℤ) + 2) = (Y : ℤ) ^ 2 - 4 by ring] at t
          omega
        have hprod : 0 < (5 * (Y : ℤ) - 2 * (X : ℤ)) * (5 * (Y : ℤ) + 2 * (X : ℤ)) := by
          rw [show (5 * (Y : ℤ) - 2 * (X : ℤ)) * (5 * (Y : ℤ) + 2 * (X : ℤ)) =
              5 * (Y : ℤ) ^ 2 - 4 * ((X : ℤ) ^ 2 - 5 * (Y : ℤ) ^ 2) by ring]
          nlinarith
        have hsum : 0 < 5 * (Y : ℤ) + 2 * (X : ℤ) := by omega
        have hx'pos : 0 < 5 * (Y : ℤ) - 2 * (X : ℤ) := by
          by_contra he
          have hh : 0 ≤ (2 * (X : ℤ) - 5 * (Y : ℤ)) * (5 * (Y : ℤ) + 2 * (X : ℤ)) :=
            mul_nonneg (by omega) (by omega)
          nlinarith
        let X' : ℕ := 5 * Y - 2 * X
        let Y' : ℕ := X - 2 * Y
        have hX'cast : (X' : ℤ) = 5 * (Y : ℤ) - 2 * (X : ℤ) := by dsimp [X']; omega
        have hY'cast : (Y' : ℤ) = (X : ℤ) - 2 * (Y : ℤ) := by dsimp [Y']; omega
        have hY'lt : Y' < Y := by omega
        have hnorm' : (X' : ℤ) ^ 2 - 5 * (Y' : ℤ) ^ 2 = 1 ∨
            (X' : ℤ) ^ 2 - 5 * (Y' : ℤ) ^ 2 = -1 := by
          rw [hX'cast, hY'cast, hnorm, h]
          left; ring
        obtain ⟨k, hXk, hYk⟩ := ih Y' hY'lt X' hnorm'
        refine ⟨k + 1, ?_, ?_⟩
        · simp only [a]
          linarith
        · simp only [b]
          linarith

theorem classify_unit (x y : ℤ)
    (h : x ^ 2 - 5 * y ^ 2 = 1 ∨ x ^ 2 - 5 * y ^ 2 = -1) :
    ∃ k : ℕ, ∃ s : ℤ, s * s = 1 ∧ ∃ t : ℤ, t * t = 1 ∧
      x = s * a k ∧ y = t * b k := by
  obtain ⟨k, hXk, hYk⟩ := classify_nat_aux y.natAbs x.natAbs (by
    rw [Int.natAbs_sq, Int.natAbs_sq]
    exact h)
  rcases Int.natAbs_eq x with hx | hx <;> rcases Int.natAbs_eq y with hy | hy
  · refine ⟨k, 1, by norm_num, 1, by norm_num, ?_, ?_⟩
    · linarith
    · linarith
  · refine ⟨k, 1, by norm_num, -1, by norm_num, ?_, ?_⟩
    · linarith
    · linarith
  · refine ⟨k, -1, by norm_num, 1, by norm_num, ?_, ?_⟩
    · linarith
    · linarith
  · refine ⟨k, -1, by norm_num, -1, by norm_num, ?_, ?_⟩
    · linarith
    · linarith

end LeanBoard.FermatEra.Five.Units
