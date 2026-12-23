import Mathlib

open MeasureTheory Function
open scoped ENNReal

namespace LoomisWhitney

/-- Cauchy–Schwarz for `[0, ∞]`-valued functions, in squared form. -/
lemma sq_lintegral_mul_le {α : Type*} [MeasurableSpace α] (μ : Measure α) {u v : α → ℝ≥0∞}
    (hu : Measurable u) (hv : Measurable v) :
    (∫⁻ a, u a * v a ∂μ) ^ 2 ≤ (∫⁻ a, u a ^ 2 ∂μ) * ∫⁻ a, v a ^ 2 ∂μ := by
  have key := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    hu.aemeasurable hv.aemeasurable
  simp only [Pi.mul_apply, ENNReal.rpow_two] at key
  have hs : ∀ a : ℝ≥0∞, (a ^ (1 / 2 : ℝ)) ^ 2 = a := fun a => by
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]; norm_num
  calc _ ≤ _ := pow_le_pow_left' key 2
    _ = _ := by rw [mul_pow, hs, hs]

/-- Three functions of two variables each, with values in `[0, ∞]`. The square of the integral over space of
`f(x, y) g(y, z) h(x, z)` is at most the product of the three plane integrals of the squares. -/
theorem loomis_whitney {f g h : ℝ → ℝ → ℝ≥0∞} (hf : Measurable (uncurry f)) (hg : Measurable (uncurry g))
    (hh : Measurable (uncurry h)) :
    (∫⁻ x, ∫⁻ y, ∫⁻ z, f x y * g y z * h x z) ^ 2 ≤
      (∫⁻ x, ∫⁻ y, f x y ^ 2) * (∫⁻ y, ∫⁻ z, g y z ^ 2) * ∫⁻ x, ∫⁻ z, h x z ^ 2 := by
  have hgy : ∀ y, Measurable (g y) := fun y => hg.comp measurable_prodMk_left
  have hhx : ∀ x, Measurable (h x) := fun x => hh.comp measurable_prodMk_left
  have hK : Measurable fun p : ℝ × ℝ => ∫⁻ z, g p.2 z * h p.1 z := by
    apply Measurable.lintegral_prod_right'
      (f := fun q : (ℝ × ℝ) × ℝ => g q.1.2 q.2 * h q.1.1 q.2)
    exact (hg.comp (measurable_fst.snd.prodMk measurable_snd)).mul
      (hh.comp (measurable_fst.fst.prodMk measurable_snd))
  have hG : Measurable fun y => ∫⁻ z, g y z ^ 2 := (hg.pow_const 2).lintegral_prod_right'
  have hH : Measurable fun x => ∫⁻ z, h x z ^ 2 := (hh.pow_const 2).lintegral_prod_right'
  have e1 : (∫⁻ x, ∫⁻ y, ∫⁻ z, f x y * g y z * h x z) =
      ∫⁻ p : ℝ × ℝ, uncurry f p * ∫⁻ z, g p.2 z * h p.1 z := by
    rw [Measure.volume_eq_prod, lintegral_prod _ (by exact (hf.mul hK).aemeasurable)]
    refine lintegral_congr fun x => lintegral_congr fun y => ?_
    simp only [mul_assoc, uncurry]
    exact lintegral_const_mul _ ((hgy y).mul (hhx x))
  have e2 : (∫⁻ p : ℝ × ℝ, uncurry f p ^ 2) = ∫⁻ x, ∫⁻ y, f x y ^ 2 := by
    rw [Measure.volume_eq_prod, lintegral_prod _ (hf.pow_const 2).aemeasurable]
    rfl
  have e3 : (∫⁻ p : ℝ × ℝ, (∫⁻ z, g p.2 z * h p.1 z) ^ 2) ≤
      (∫⁻ y, ∫⁻ z, g y z ^ 2) * ∫⁻ x, ∫⁻ z, h x z ^ 2 := by
    calc _ ≤ ∫⁻ p : ℝ × ℝ, (∫⁻ z, h p.1 z ^ 2) * ∫⁻ z, g p.2 z ^ 2 :=
          lintegral_mono fun p => (sq_lintegral_mul_le _ (hgy p.2) (hhx p.1)).trans_eq
            (mul_comm _ _)
      _ = _ := by
          rw [Measure.volume_eq_prod, lintegral_prod_mul hH.aemeasurable hG.aemeasurable, mul_comm]
  rw [e1, mul_assoc, ← e2]
  exact (sq_lintegral_mul_le _ hf hK).trans (mul_le_mul_right e3 _)

end LoomisWhitney
