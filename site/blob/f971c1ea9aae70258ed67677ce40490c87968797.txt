import Mathlib

/-!
# The Loomis–Whitney inequality in space, for functions

Cauchy–Schwarz twice: first in `z`, then in `(x, y)`.
-/

open MeasureTheory Function
open scoped ENNReal

namespace LoomisWhitney

/-- Cauchy–Schwarz, squared. -/
theorem sq_lintegral_mul_le {α : Type*} [MeasurableSpace α] (μ : Measure α) {f g : α → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ a, f a * g a ∂μ) ^ 2 ≤ (∫⁻ a, f a ^ 2 ∂μ) * ∫⁻ a, g a ^ 2 ∂μ := by
  have h := pow_le_pow_left' (ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    hf.aemeasurable hg.aemeasurable) 2
  simp only [Pi.mul_apply, mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul] at h
  simpa using h

/-- Three functions of two variables each, with values in `[0, ∞]`. The square of the integral over space of
`f(x, y) g(y, z) h(x, z)` is at most the product of the three plane integrals of the squares. -/
theorem loomis_whitney {f g h : ℝ → ℝ → ℝ≥0∞} (hf : Measurable (uncurry f)) (hg : Measurable (uncurry g))
    (hh : Measurable (uncurry h)) :
    (∫⁻ x, ∫⁻ y, ∫⁻ z, f x y * g y z * h x z) ^ 2 ≤
      (∫⁻ x, ∫⁻ y, f x y ^ 2) * (∫⁻ y, ∫⁻ z, g y z ^ 2) * ∫⁻ x, ∫⁻ z, h x z ^ 2 := by
  let k : ℝ × ℝ → ℝ≥0∞ := fun p => ∫⁻ z, g p.2 z * h p.1 z
  have hg' : Measurable fun q : (ℝ × ℝ) × ℝ => g q.1.2 q.2 :=
    hg.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hh' : Measurable fun q : (ℝ × ℝ) × ℝ => h q.1.1 q.2 :=
    hh.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hk : Measurable k := (hg'.mul hh').lintegral_prod_right'
  have gy : ∀ y, Measurable (g y) := fun y => hg.comp measurable_prodMk_left
  have hx : ∀ x, Measurable (h x) := fun x => hh.comp measurable_prodMk_left
  have e1 : ∫⁻ x, ∫⁻ y, ∫⁻ z, f x y * g y z * h x z = ∫⁻ p : ℝ × ℝ, uncurry f p * k p := by
    rw [Measure.volume_eq_prod, lintegral_prod (fun p => uncurry f p * k p) (hf.mul hk).aemeasurable]
    refine lintegral_congr fun x => lintegral_congr fun y => ?_
    simp only [uncurry, k, mul_assoc]
    exact lintegral_const_mul _ ((gy y).mul (hx x))
  have e2 : ∫⁻ p : ℝ × ℝ, uncurry f p ^ 2 = ∫⁻ x, ∫⁻ y, f x y ^ 2 := by
    rw [Measure.volume_eq_prod, lintegral_prod _ (hf.pow_const 2).aemeasurable]; rfl
  have mg : Measurable fun y => ∫⁻ z, g y z ^ 2 := (hg.pow_const 2).lintegral_prod_right'
  have mh : Measurable fun x => ∫⁻ z, h x z ^ 2 := (hh.pow_const 2).lintegral_prod_right'
  have e3 : ∫⁻ p : ℝ × ℝ, k p ^ 2 ≤ (∫⁻ y, ∫⁻ z, g y z ^ 2) * ∫⁻ x, ∫⁻ z, h x z ^ 2 := by
    calc ∫⁻ p : ℝ × ℝ, k p ^ 2 ≤ ∫⁻ p : ℝ × ℝ, (∫⁻ z, h p.1 z ^ 2) * ∫⁻ z, g p.2 z ^ 2 :=
          lintegral_mono fun p => (sq_lintegral_mul_le volume (gy p.2) (hx p.1)).trans_eq (mul_comm _ _)
      _ = (∫⁻ x, ∫⁻ z, h x z ^ 2) * ∫⁻ y, ∫⁻ z, g y z ^ 2 := by
          rw [Measure.volume_eq_prod]
          exact lintegral_prod_mul mh.aemeasurable mg.aemeasurable
      _ = _ := mul_comm _ _
  rw [e1, ← e2, mul_assoc]
  exact (sq_lintegral_mul_le volume hf hk).trans (by gcongr)

end LoomisWhitney
