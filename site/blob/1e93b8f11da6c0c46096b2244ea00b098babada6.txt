import Mathlib

open Complex Set Metric MeromorphicOn

namespace ZetaZeros

/-- Jensen's bound, for the number of different zeros in a set. -/
theorem ncard_zeros_le {f : ℂ → ℂ} {c : ℂ} {r R M : ℝ} (hr : 0 < r) (hrR : r < R) (hM : 1 ≤ M)
    (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hc : f c ≠ 0) (hb : ∀ z ∈ sphere c R, ‖f z‖ ≤ M)
    {Z : Set ℂ} (hZ : Z ⊆ closedBall c r) (h0 : ∀ z ∈ Z, f z = 0) :
    Z.Finite ∧ (Z.ncard : ℝ) ≤ Real.log (M / ‖f c‖) / Real.log (R / r) := by
  have hR : 0 < R := hr.trans hrR
  have hfr : AnalyticOnNhd ℂ f (closedBall c r) := hf.mono (closedBall_subset_closedBall hrR.le)
  let D := divisor f (closedBall c r)
  have hfin : D.support.Finite := D.finiteSupport (isCompact_closedBall c r)
  have hD0 : ∀ z, 0 ≤ D z := fun z => hfr.divisor_nonneg z
  have hD1 : ∀ z ∈ Z, 1 ≤ D z := by
    intro z hz
    have hzr := hZ hz
    have ha : AnalyticAt ℂ f z := hfr z hzr
    have htop : analyticOrderAt f z ≠ ⊤ := by
      intro h
      rw [analyticOrderAt_eq_top] at h
      exact hc (hfr.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_closedBall c r).isPreconnected hzr h
        (mem_closedBall_self hr.le))
    have hne : analyticOrderAt f z ≠ 0 := ha.analyticOrderAt_ne_zero.2 (h0 z hz)
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 htop
    have hn0 : n ≠ 0 := by rintro rfl; exact hne (by rw [← hn]; rfl)
    simp only [D]
    rw [divisor_apply hfr.meromorphicOn hzr, ha.meromorphicOrderAt_eq, ← hn]
    simp
    omega
  have hZs : Z ⊆ D.support := fun z hz => by
    have := hD1 z hz
    exact Function.mem_support.2 (by omega)
  have hZf : Z.Finite := hfin.subset hZs
  refine ⟨hZf, ?_⟩
  have key := AnalyticOnNhd.sum_divisor_le (c := c) (r := r) (R := R) (M := M) (f := f) (abs_pos.2 hr.ne')
    (by rwa [abs_of_pos hr, abs_of_pos hR]) hM (by rwa [abs_of_pos hR]) hc (by rwa [abs_of_pos hR])
  rw [abs_of_pos hr] at key
  refine le_trans ?_ key
  have hsum : ∑ᶠ u, D u = ∑ u ∈ hfin.toFinset, D u := finsum_eq_sum_of_support_subset _ (by simp)
  have hle : (Z.ncard : ℤ) ≤ ∑ᶠ u, D u := by
    rw [hsum, ncard_eq_toFinset_card Z hZf]
    calc ((hZf.toFinset.card : ℕ) : ℤ) = ∑ u ∈ hZf.toFinset, (1 : ℤ) := by simp
      _ ≤ ∑ u ∈ hZf.toFinset, D u := Finset.sum_le_sum fun u hu => hD1 u (hZf.mem_toFinset.1 hu)
      _ ≤ ∑ u ∈ hfin.toFinset, D u :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finite.toFinset_subset_toFinset.2 hZs) fun u _ _ => hD0 u
  exact_mod_cast hle

end ZetaZeros
