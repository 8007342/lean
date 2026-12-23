import Mathlib

open MeasureTheory Function
open scoped ENNReal

namespace LoomisWhitney

lemma sq_half (a : ℝ≥0∞) : (a ^ (1 / 2 : ℝ)) ^ 2 = a := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

lemma cs {u v : ℝ → ℝ≥0∞} (hu : Measurable u) (hv : Measurable v) :
    ∫⁻ t, u t * v t ≤ (∫⁻ t, u t ^ 2) ^ (1 / 2 : ℝ) * (∫⁻ t, v t ^ 2) ^ (1 / 2 : ℝ) := by
  simpa using ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
    hu.aemeasurable hv.aemeasurable

/-- Three functions of two variables each, with values in `[0, ∞]`. The square of the integral over space of
`f(x, y) g(y, z) h(x, z)` is at most the product of the three plane integrals of the squares. -/
theorem loomis_whitney {f g h : ℝ → ℝ → ℝ≥0∞} (hf : Measurable (uncurry f)) (hg : Measurable (uncurry g))
    (hh : Measurable (uncurry h)) :
    (∫⁻ x, ∫⁻ y, ∫⁻ z, f x y * g y z * h x z) ^ 2 ≤
      (∫⁻ x, ∫⁻ y, f x y ^ 2) * (∫⁻ y, ∫⁻ z, g y z ^ 2) * ∫⁻ x, ∫⁻ z, h x z ^ 2 := by
  have hF : Measurable fun x => (∫⁻ y, f x y ^ 2) ^ (1 / 2 : ℝ) :=
    (Measurable.lintegral_prod_right (hf.pow_const 2)).pow_const _
  have hG : Measurable fun y => (∫⁻ z, g y z ^ 2) ^ (1 / 2 : ℝ) :=
    (Measurable.lintegral_prod_right (hg.pow_const 2)).pow_const _
  have hH : Measurable fun x => (∫⁻ z, h x z ^ 2) ^ (1 / 2 : ℝ) :=
    (Measurable.lintegral_prod_right (hh.pow_const 2)).pow_const _
  have h1 (x y : ℝ) : ∫⁻ z, f x y * g y z * h x z ≤
      f x y * (∫⁻ z, g y z ^ 2) ^ (1 / 2 : ℝ) * (∫⁻ z, h x z ^ 2) ^ (1 / 2 : ℝ) := by
    have hgy : Measurable (g y) := hg.of_uncurry_left
    have hhx : Measurable (h x) := hh.of_uncurry_left
    simp only [mul_assoc]
    rw [lintegral_const_mul _ (by fun_prop)]
    gcongr
    exact cs hgy hhx
  have h2 (x : ℝ) : ∫⁻ y, ∫⁻ z, f x y * g y z * h x z ≤
      (∫⁻ y, ∫⁻ z, g y z ^ 2) ^ (1 / 2 : ℝ) *
        ((∫⁻ y, f x y ^ 2) ^ (1 / 2 : ℝ) * (∫⁻ z, h x z ^ 2) ^ (1 / 2 : ℝ)) := by
    have hfx : Measurable (f x) := hf.of_uncurry_left
    refine (lintegral_mono (h1 x)).trans ?_
    rw [lintegral_mul_const _ (by fun_prop)]
    have := cs hfx hG
    simp only [sq_half] at this
    calc _ ≤ _ := mul_le_mul_left this _
      _ = _ := by ring
  have h3 := cs hF hH
  simp only [sq_half] at h3
  calc _ ≤ ((∫⁻ y, ∫⁻ z, g y z ^ 2) ^ (1 / 2 : ℝ) * ((∫⁻ x, ∫⁻ y, f x y ^ 2) ^ (1 / 2 : ℝ) *
        (∫⁻ x, ∫⁻ z, h x z ^ 2) ^ (1 / 2 : ℝ))) ^ 2 := by
        gcongr
        refine (lintegral_mono h2).trans ?_
        rw [lintegral_const_mul _ (by fun_prop)]
        gcongr
    _ = _ := by
        simp only [mul_pow, sq_half]
        ring

end LoomisWhitney
