import LeanBoard.EulerReverse.TimeReversal
import LeanBoard.Decay.Rest

/-!
# With friction the film cannot run backwards

Two theorems, in every dimension.

* `reverse_neg_viscosity`: the film run backwards solves the equations with the viscosity `-ν` in the place of `ν`. For
  `ν = 0` this is `euler_reverse_periodic`.
* `only_rest_reverses`: let `ν > 0`. If a flow and its film run backwards both solve the equations with viscosity `ν`,
  each with **any** pressure, then the flow is the same constant velocity everywhere, at all times. The reason: both
  must come to rest (`comes_to_rest`), so the stirring at the start is smaller than itself, unless it is 0.
-/

open Set MeasureTheory ClayNavierStokes LeanBoard.NS3D LeanBoard.Decay
open scoped ContDiff Laplacian

namespace LeanBoard.EulerReverse

variable {n : ℕ} {nu T : ℝ} {u₀ : Space n → Space n} {v : Space n → ℝ → Space n} {p : Space n → ℝ → ℝ}

/-- **The general law:** backwards, friction works with the wrong sign. The film run backwards solves the equations with
the viscosity `-ν`, with the same pressure. -/
theorem reverse_neg_viscosity (hT : 0 < T) (h : PeriodicSolutionOn (Icc 0 T) nu u₀ v p) :
    PeriodicSolutionOn (Icc 0 T) (-nu) (fun x => -v x T) (fun x t => -v x (T - t)) (fun x t => p x (T - t)) := by
  have hr : ∀ t ∈ Icc 0 T, T - t ∈ Icc 0 T := fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hm : ContDiff ℝ ∞ fun z : Space n × ℝ => (z.1, T - z.2) := by fun_prop
  have hmaps : MapsTo (fun z : Space n × ℝ => (z.1, T - z.2)) (univ ×ˢ Icc 0 T) (univ ×ˢ Icc 0 T) :=
    fun z hz => ⟨mem_univ _, hr _ hz.2⟩
  have hfd : ∀ t x, fderiv ℝ (fun y => -v y (T - t)) x = -fderiv ℝ (v · (T - t)) x := fun t x => fderiv_neg
  refine ⟨fun x t ht => ?_, fun x t ht => ?_, fun x => by simp, (h.velocity_smooth.comp hm.contDiffOn hmaps).neg,
    h.pressure_smooth.comp hm.contDiffOn hmaps,
    fun t ht x i => congrArg Neg.neg (h.isOnePeriodic_velocity _ (hr t ht) x i),
    fun t ht x i => h.isOnePeriodic_pressure _ (hr t ht) x i⟩
  · have hv : ContDiffOn ℝ ∞ (v x ·) (Icc 0 T) :=
      h.velocity_smooth.comp (t := univ ×ˢ Icc 0 T) (contDiff_const.prodMk contDiff_id).contDiffOn
        fun s hs => ⟨mem_univ _, hs⟩
    have h1 : HasDerivWithinAt (fun s : ℝ => T - s) (-1) (Icc 0 T) t := by
      simpa using (hasDerivWithinAt_id t (Icc 0 T)).const_sub T
    have h2 := ((hv.differentiableOn (by simp) (T - t) (hr t ht)).hasDerivWithinAt.scomp t h1 hr).fun_neg
    have h3 : derivWithin (fun s => -v x (T - s)) (Icc 0 T) t = derivWithin (v x ·) (Icc 0 T) (T - t) := by
      simpa [Function.comp_def] using h2.derivWithin (uniqueDiffOn_Icc hT t ht)
    have h4 : Δ (fun y => -v y (T - t)) x = -Δ (v · (T - t)) x :=
      congrFun (InnerProductSpace.laplacian_neg (f := (v · (T - t)))) x
    rw [h3, hfd, h4]
    simpa [map_neg, neg_neg] using h.navier_stokes x (T - t) (hr t ht)
  · have h1 := h.div_free x _ (hr t ht)
    rw [divergence_eq_sum] at h1 ⊢
    have hn : ∀ (A : Space n →L[ℝ] Space n) y, (-A) y = -A y := fun _ _ => rfl
    simp only [hfd, hn, PiLp.neg_apply, Finset.sum_neg_distrib, h1, neg_zero]

private lemma nsOn {J : Set ℝ} (h : PeriodicSolutionOn J nu u₀ v p) : NSOn nu J v p := fun t ht =>
  ⟨fun x => h.navier_stokes x t ht, fun x => h.div_free x t ht, fun x => h.velocity_smooth (x, t) ⟨mem_univ _, ht⟩,
    fun x => h.pressure_smooth (x, t) ⟨mem_univ _, ht⟩, h.isOnePeriodic_velocity t ht, h.isOnePeriodic_pressure t ht⟩

/-- **Friction gives time its direction.** Let `ν > 0`, and let `(v, p)` be a smooth periodic solution on `[0, T]`. If
the film run backwards is a solution too, with the same `ν` and with any pressure `q`, then nothing is stirred at all:
the velocity is one constant, everywhere and at all times up to `T`. -/
theorem only_rest_reverses (hnu : 0 < nu) (hT : 0 < T) (h : PeriodicSolutionOn (Icc 0 T) nu u₀ v p)
    {w₀ : Space n → Space n} {q : Space n → ℝ → ℝ}
    (hr : PeriodicSolutionOn (Icc 0 T) nu w₀ (fun x t => -v x (T - t)) q) :
    ∃ c, ∀ t ∈ Icc 0 T, ∀ x, v x t = c := by
  have hTT : T ∈ Icc 0 T := ⟨hT.le, le_rfl⟩
  set m := ∫ y in box n, v y 0 with hm
  have a := comes_to_rest hnu.le hT (nsOn h) hTT
  have b := comes_to_rest hnu.le hT (nsOn hr) hTT
  have hneg : ∀ x : Space n, ∀ s, ‖-v x s - -m‖ = ‖v x s - m‖ := fun x s => by
    rw [← norm_neg]
    congr 1
    abel
  simp only [sub_self, sub_zero, integral_neg, mean_eq hT (nsOn h) hTT, ← hm, hneg] at a b
  set E := ∫ x in box n, ‖v x 0 - m‖ ^ 2 with hE
  set e := Real.exp (-(8 * Real.pi ^ 2 * nu * T)) with he
  have he0 : 0 < e := Real.exp_pos _
  have he1 : e < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 (by positivity))
  have hE0 : 0 ≤ E := integral_nonneg fun x => by positivity
  have hEz : E = 0 := by
    have h1 : E ≤ e * (e * E) := b.trans (mul_le_mul_of_nonneg_left a he0.le)
    nlinarith [mul_nonneg he0.le hE0]
  refine ⟨m, fun t ht x => sub_eq_zero.1 (eq_zero_of_integral_box (g := fun x => v x t - m) ?_ ?_ ?_ x)⟩
  · exact (slice_contDiff ht (nsOn h t ht).vel).continuous.sub continuous_const
  · exact fun x i => congrArg (· - m) (h.isOnePeriodic_velocity t ht x i)
  · refine le_antisymm ?_ (integral_nonneg fun x => by positivity)
    have h1 := comes_to_rest hnu.le hT (nsOn h) ht
    rwa [← hm, ← hE, hEz, mul_zero] at h1

end LeanBoard.EulerReverse
