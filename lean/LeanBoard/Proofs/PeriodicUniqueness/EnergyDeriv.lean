import LeanBoard.Proofs.PeriodicUniqueness.Basic

open ContDiff Set InnerProductSpace MeasureTheory
open scoped Laplacian

namespace ClayNavierStokes

variable {n : ℕ}

/-- The energy may be differentiated under the integral. -/
theorem hasDerivWithinAt_energy {d : Space n → ℝ → Space n}
    (hd : ContDiffOn ℝ ∞ (↿d) (univ ×ˢ Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => ∫ x in box n, ‖d x s‖ ^ 2)
      (∫ x in box n, 2 * inner ℝ (derivWithin (d x ·) (Ici 0) t) (d x t)) (Ici 0) t := by
  let D : Space n × ℝ → Space n := fun z => fderivWithin ℝ (↿d) (halfSpace n) z (0, 1)
  let G : Space n × ℝ → ℝ := fun z => 2 * inner ℝ (D z) (d z.1 z.2)
  have hD : ContinuousOn D (halfSpace n) :=
    (continuousOn_fderivWithin_joint hd).clm_apply continuousOn_const
  have hG : ContinuousOn G (halfSpace n) := continuousOn_const.mul (hD.inner hd.continuousOn)
  have hder : ∀ x, ∀ s ≥ 0, HasDerivWithinAt (fun r => ‖d x r‖ ^ 2) (G (x, s)) (Ici 0) s := by
    intro x s hs
    have h := (hasDerivWithinAt_time hd x hs).norm_sq
    rwa [real_inner_comm] at h
  have hdw : ∀ x, derivWithin (d x ·) (Ici 0) t = D (x, t) := fun x =>
    (hasDerivWithinAt_time hd x ht).derivWithin (uniqueDiffOn_Ici 0 t ht)
  have hsq : ∀ s ≥ 0, Continuous fun x => ‖d x s‖ ^ 2 := fun s hs =>
    (contDiff_slice hd hs).continuous.norm.pow 2
  obtain ⟨C, hC⟩ := (isCompact_cube.prod isCompact_Icc).exists_bound_of_continuousOn
    (hG.mono (prod_mono (subset_univ (cube n)) (Icc_subset_Ici_self : Icc (0 : ℝ) (t + 1) ⊆ Ici 0)))
  simp_rw [hdw]
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hev : ∀ᶠ s in nhdsWithin t (Ici 0 \ {t}), s ∈ Icc 0 (t + 1) ∧ s ≠ t := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iic_mem_nhds (lt_add_one t))] with s h1 h2
    exact ⟨⟨h1.1, h2⟩, h1.2⟩
  have main : Filter.Tendsto (fun s => ∫ x in box n, slope (fun r => ‖d x r‖ ^ 2) t s)
      (nhdsWithin t (Ici 0 \ {t})) (nhds (∫ x in box n, G (x, t))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => C) ?_ ?_
      (integrableOn_box continuous_const) ?_
    · filter_upwards [hev] with s hs
      simp_rw [slope_def_field]
      exact (((hsq s hs.1.1).sub (hsq t ht)).div_const _).aestronglyMeasurable
    · filter_upwards [hev] with s hs
      refine (ae_restrict_iff' measurableSet_box).2 (.of_forall fun x hx => ?_)
      have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Icc 0 (t + 1))
        (f := fun r => ‖d x r‖ ^ 2) (f' := fun r => G (x, r))
        (fun r hr => (hder x r hr.1).mono Icc_subset_Ici_self)
        (fun r hr => hC (x, r) ⟨box_subset_cube hx, hr⟩) (convex_Icc _ _) ⟨ht, by linarith⟩ hs.1
      rw [slope_def_field, norm_div, div_le_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 hs.2))]
      exact hm
    · exact .of_forall fun x => hasDerivWithinAt_iff_tendsto_slope.1 (hder x t ht)
  refine main.congr' ?_
  filter_upwards [hev] with s hs
  simp_rw [slope_def_field]
  rw [integral_div, integral_sub (integrableOn_box (hsq s hs.1.1)) (integrableOn_box (hsq t ht))]

end ClayNavierStokes
