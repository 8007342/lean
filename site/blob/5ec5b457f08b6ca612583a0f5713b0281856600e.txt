import LeanBoard.Proofs.LiouvilleSpace.Growth

/-!
# Liouville's theorem for harmonic functions on `n`-dimensional space

Only integration by parts is used. The integral of `f ^ 2` over a ball grows at most like the volume. Each derivative
grows more slowly by two powers of the radius, and a harmonic function that grows more slowly than the volume is 0.
-/

open ContDiff MeasureTheory Metric
open scoped Laplacian

namespace LiouvilleSpace

/-- A smooth function on `n`-dimensional space whose Laplacian is 0 everywhere, and which is bounded, is constant. -/
theorem liouville_space {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ ∞ f) (hΔ : ∀ x, Δ f x = 0)
    (hb : ∃ M, ∀ x, |f x| ≤ M) : ∀ x y, f x = f y := by
  obtain ⟨M, hM⟩ := hb
  have hh : Harm f := ⟨hf, fun x => by rw [← laplacian_eq_sum hf, hΔ]⟩
  have hg : Growth n f := by
    let v := (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal
    refine ⟨v * M ^ 2, fun R hR => ?_⟩
    have hR0 : 0 < R := by linarith
    calc ∫ x in closedBall 0 R, f x ^ 2 ≤ ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin n)) R, M ^ 2 := by
          refine setIntegral_mono_on (integrableOn_sq hf.continuous R)
            (continuousOn_const.integrableOn_compact (isCompact_closedBall _ _)) measurableSet_closedBall fun x _ => ?_
          exact sq_le_sq.2 ((hM x).trans (le_abs_self M))
      _ = v * M ^ 2 * R ^ (n : ℝ) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Measure.addHaar_closedBall _ _ hR0.le, ENNReal.toReal_mul,
            ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin, Real.rpow_natCast]
          ring
  refine eq_const_of_pd hf fun i => ?_
  exact Harm.eq_zero_of_growth n (by linarith : (n : ℝ) - 2 < n)
    (by linarith [Nat.cast_nonneg (α := ℝ) n]) (hh.pd i) (hg.pd hh i)

end LiouvilleSpace
