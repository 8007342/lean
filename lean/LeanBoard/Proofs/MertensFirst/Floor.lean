import Mathlib

namespace Mertens

/-- Rounding `x ≥ 1` down changes its logarithm by at most `log 2`. -/
theorem abs_log_floor_sub_log_le {x : ℝ} (hx : 1 ≤ x) : |Real.log ⌊x⌋₊ - Real.log x| ≤ Real.log 2 := by
  have h1 : 1 ≤ ⌊x⌋₊ := by simpa
  have h1' : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast h1
  have h0 : (0 : ℝ) < ⌊x⌋₊ := by linarith
  have hle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hlt := Nat.lt_floor_add_one x
  have a := Real.log_le_log h0 hle
  have b := Real.log_le_log (by linarith) (show x ≤ 2 * ⌊x⌋₊ by linarith)
  rw [Real.log_mul (by norm_num) h0.ne'] at b
  rw [abs_le]
  constructor <;> linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)]

end Mertens
