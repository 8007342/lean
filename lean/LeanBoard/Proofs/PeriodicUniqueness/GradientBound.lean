import LeanBoard.Proofs.PeriodicUniqueness.Basic

open ContDiff Set InnerProductSpace MeasureTheory
open scoped Laplacian

namespace ClayNavierStokes

variable {n : ℕ}

/-- On a bounded time interval the gradient of a smooth periodic flow is bounded. -/
theorem exists_fderiv_bound {v : Space n → ℝ → Space n}
    (hv : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ici 0)) (hvp : ∀ t ≥ 0, IsOnePeriodic (v · t)) (T : ℝ) :
    ∃ M, 0 ≤ M ∧ ∀ t ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (v · t) x‖ ≤ M := by
  have hc : ContinuousOn (fun z => (fderivWithin ℝ (↿v) (halfSpace n) z).comp (.inl ℝ (Space n) ℝ))
      (cube n ×ˢ Icc 0 T) :=
    ((continuousOn_fderivWithin_joint hv).mono
      (prod_mono (subset_univ _) Icc_subset_Ici_self)).clm_comp continuousOn_const
  obtain ⟨M, hM⟩ := (isCompact_cube.prod isCompact_Icc).exists_bound_of_continuousOn hc
  refine ⟨max M 0, le_max_right _ _, fun t ht x => ?_⟩
  obtain ⟨m, hm⟩ := exists_add_int_mem_box x
  rw [← (hvp t ht.1).fderiv.add_int m x, (hasFDerivAt_space hv _ ht.1).fderiv]
  exact (hM (_, t) ⟨box_subset_cube hm, ht⟩).trans (le_max_left _ _)

end ClayNavierStokes
