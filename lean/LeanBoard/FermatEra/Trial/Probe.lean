import LeanBoard.FermatEra.Library.Books

/-! Probes: which omega goals leave names off the era list. Not part of the result. -/

namespace LeanBoard.FermatEra.Trial.Probe

theorem q01 (a b : ℤ) (h : a < b) : a + 1 ≤ b := by omega
theorem q02 (a : ℤ) (h : 0 < a) (h2 : a ≠ 1) : 2 ≤ a := by omega
theorem q03 (a q : ℤ) (h : a = 4 * q + 2) (h3 : 3 ≤ a) : 1 ≤ q := by omega
theorem q04 (a : ℤ) (h : a % 2 = 1) : a % 4 = 1 ∨ a % 4 = 3 := by omega
theorem q05 (a : ℤ) (h : a % 4 = 2) : ∃ q, a = 4 * q + 2 := ⟨a / 4, by omega⟩
theorem q06 (m : ℕ) (h : m = 0) (h' : 0 < m) : False := by omega
theorem q07 (d m : ℕ) (h : d ≤ m) (h' : d ≠ m) : d < m := by omega
theorem q08 (n : ℕ) (h : 3 ≤ n) : 0 < n := by omega
theorem q09 (d : ℕ) : 2 ≤ d + 2 := by omega
theorem q10 (n : ℕ) (h : n % 2 = 1) : n % 4 = 1 ∨ n % 4 = 3 := by omega

end LeanBoard.FermatEra.Trial.Probe
