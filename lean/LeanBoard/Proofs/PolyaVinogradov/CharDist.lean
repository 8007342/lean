import Mathlib

open Real

namespace PolyaVinogradov

/-- `sin (π t)` is at least twice the distance from `t` to the nearer of 0 and 1. -/
theorem two_mul_min_le_sin {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 2 * min t (1 - t) ≤ sin (π * t) := by
  have half : ∀ s : ℝ, 0 ≤ s → s ≤ 1 / 2 → 2 * s ≤ sin (π * s) := by
    intro s hs hs'
    have h := mul_le_sin (x := π * s) (by positivity) (by nlinarith [pi_pos])
    have e : 2 / π * (π * s) = 2 * s := by field_simp
    rwa [e] at h
  rcases le_total t (1 / 2) with h | h
  · rw [min_eq_left (by linarith)]
    exact half t h0 h
  · rw [min_eq_right (by linarith), ← sin_pi_sub, show π - π * t = π * (1 - t) by ring]
    exact half (1 - t) (by linarith) (by linarith)

/-- The additive character at `a ≠ 0` is far from 1, unless `a` is close to a multiple of `q`. -/
theorem two_div_norm_stdAddChar_sub_one_le {q : ℕ} [NeZero q] {a : ZMod q} (ha : a ≠ 0) :
    ZMod.stdAddChar a ≠ 1 ∧
      2 / ‖(ZMod.stdAddChar a : ℂ) - 1‖ ≤ q / 2 * (1 / (a.val : ℝ) + 1 / ((q : ℝ) - a.val)) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hv : (0 : ℝ) < a.val := by exact_mod_cast Nat.pos_of_ne_zero ((ZMod.val_ne_zero a).2 ha)
  have hv' : (a.val : ℝ) < q := by exact_mod_cast ZMod.val_lt a
  have hw : (0 : ℝ) < q - a.val := by linarith
  have e : (ZMod.stdAddChar a : ℂ) = Complex.exp (Complex.I * ((2 * π * (a.val / q) : ℝ) : ℂ)) := by
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
    congr 1
    push_cast
    ring
  have s := two_mul_min_le_sin (t := a.val / q) (by positivity) ((div_le_one hq).2 hv'.le)
  have m : 0 < min ((a.val : ℝ) / q) (1 - a.val / q) := by
    refine lt_min (by positivity) ?_
    rw [sub_pos, div_lt_one hq]; exact hv'
  have hn : ‖(ZMod.stdAddChar a : ℂ) - 1‖ = 2 * sin (π * (a.val / q)) := by
    rw [e, Complex.norm_exp_I_mul_ofReal_sub_one, show 2 * π * ((a.val : ℝ) / q) / 2 = π * (a.val / q) by ring,
      Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have hpos : 0 < ‖(ZMod.stdAddChar a : ℂ) - 1‖ := by rw [hn]; linarith
  refine ⟨fun h => by simp [h] at hpos, ?_⟩
  have low : 4 * min ((a.val : ℝ) / q) (1 - a.val / q) ≤ ‖(ZMod.stdAddChar a : ℂ) - 1‖ := by rw [hn]; linarith
  calc 2 / ‖(ZMod.stdAddChar a : ℂ) - 1‖ ≤ 2 / (4 * min ((a.val : ℝ) / q) (1 - a.val / q)) := by gcongr
    _ ≤ q / 2 * (1 / (a.val : ℝ) + 1 / ((q : ℝ) - a.val)) := by
        rcases min_choice ((a.val : ℝ) / q) (1 - a.val / q) with h | h
        · rw [h]
          have : 2 / (4 * ((a.val : ℝ) / q)) = q / 2 * (1 / a.val) := by field_simp; norm_num
          rw [this]
          gcongr
          linarith [one_div_pos.2 hw]
        · rw [h]
          have : 2 / (4 * (1 - (a.val : ℝ) / q)) = q / 2 * (1 / (q - a.val)) := by
            have : 1 - (a.val : ℝ) / q = (q - a.val) / q := by field_simp
            rw [this]; field_simp; norm_num
          rw [this]
          gcongr
          linarith [one_div_pos.2 hv]

end PolyaVinogradov
