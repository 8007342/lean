import LeanBoard.FermatEra.Trial3.Form

/-!
# Trial 3, target 2: Sophie Germain's first case for every odd prime `p` with `2p + 1` prime

Trial 2's `germain_of_little` left two kinds of hypotheses about `q = 2p + 1`: Fermat's little theorem at `q`,
now in the
library (`fermat_1640_little`), and `q ∤ 1, 3, p, p − 1, p + 1`, now from `not_dvd_small` (all are positive and
below `q`).
-/

namespace LeanBoard.FermatEra.Trial3

open LeanBoard.FermatEra.Library LeanBoard.FermatEra.Trial2

theorem add_two_ge {x : ℤ} (h : 1 ≤ x) : 1 ≤ x + 2 := by omega

theorem oddCount_pos (k : ℕ) : 1 ≤ Trial.oddCount k := by
  induction k using Nat.rec with
  | zero => exact (show (1 : ℤ) ≤ 1 by omega)
  | succ k ih =>
    exact (show 1 ≤ Trial.oddCount k + 2 from add_two_ge ih)

/-- An odd prime is `2k + 3`. -/
theorem odd_prime_form {p : ℕ} (hp : EPrime p) (h2 : p ≠ 2) : ∃ j, p = 2 * (j + 1) + 1 := by
  obtain ⟨k, rfl⟩ := odd_of_eprime hp h2
  cases k using Nat.casesOn with
  | zero => exact absurd hp.1 (show ¬ 1 < 1 by omega)
  | succ j => exact ⟨j, rfl⟩

/-- **Sophie Germain's theorem, first case**: if `p` is an odd prime and `2p + 1` is a prime, then `xᵖ + yᵖ = zᵖ` has no
solution with `p` measuring none of `x, y, z`. -/
theorem sophie_germain {p : ℕ} (hp : EPrime p) (h2 : p ≠ 2) (hq : EPrime (2 * p + 1)) {x y z : ℤ}
    (hx : ¬ (p : ℤ) ∣ x) (hy : ¬ (p : ℤ) ∣ y) (hz : ¬ (p : ℤ) ∣ z) : x ^ p + y ^ p ≠ z ^ p := by
  obtain ⟨j, rfl⟩ := odd_prime_form hp h2
  have hP := oddCount_pos j
  have hP' : Trial.oddCount (j + 1) = Trial.oddCount j + 2 := rfl
  have hQ : ((2 * (2 * (j + 1) + 1) + 1 : ℕ) : ℤ) = 2 * Trial.oddCount (j + 1) + 1 := by
    rw [oddCount_cast]; rfl
  refine germain_of_little hp hq ?_ ?_ ?_ ?_ ?_ ?_ hx hy hz
  · intro a
    by_cases ha : ((2 * (2 * (j + 1) + 1) + 1 : ℕ) : ℤ) ∣ a
    · exact Or.inl ha
    · exact Or.inr (fermat_1640_little hq ha)
  all_goals
    rw [hQ]
    exact not_dvd_small (by linarith) (by linarith)

end LeanBoard.FermatEra.Trial3
