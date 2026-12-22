import Mathlib

namespace PolyaVinogradov

/-- A geometric sum on the unit circle is at most `2 / |z - 1|`, however long it is. -/
theorem norm_geom_sum_Ico_le {z : ℂ} (hz : ‖z‖ = 1) (h1 : z ≠ 1) (M N : ℕ) :
    ‖∑ n ∈ Finset.Ico M N, z ^ n‖ ≤ 2 / ‖z - 1‖ := by
  rcases le_total M N with h | h
  · rw [geom_sum_Ico h1 h, norm_div]
    gcongr
    calc ‖z ^ N - z ^ M‖ ≤ ‖z ^ N‖ + ‖z ^ M‖ := norm_sub_le _ _
      _ = 2 := by simp [hz]; norm_num
  · rw [Finset.Ico_eq_empty (by omega)]
    simp only [Finset.sum_empty, norm_zero]
    positivity

end PolyaVinogradov
