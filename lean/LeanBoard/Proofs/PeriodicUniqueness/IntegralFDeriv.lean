import LeanBoard.Proofs.PeriodicUniqueness.Basic

open ContDiff Set InnerProductSpace MeasureTheory
open scoped Laplacian

namespace ClayNavierStokes

variable {n : ℕ}

/-- The integral of a derivative of a periodic function over one period is 0. -/
theorem integral_box_fderiv {g : Space n → ℝ} (hg : ContDiff ℝ 1 g) (hp : IsOnePeriodic g)
    (i : Fin n) : ∫ x in box n, fderiv ℝ g x (EuclideanSpace.single i 1) = 0 := by
  obtain _ | n := n
  · exact i.elim0
  let L : (Fin (n + 1) → ℝ) →L[ℝ] Space (n + 1) := (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm
  have hL : ∀ y, L y = WithLp.toLp 2 y := fun y => rfl
  have hd : Differentiable ℝ g := hg.differentiable one_ne_zero
  have hdc : Continuous (fderiv ℝ g) := hg.continuous_fderiv one_ne_zero
  have move : ∫ x in box (n + 1), fderiv ℝ g x (EuclideanSpace.single i 1) =
      ∫ y in Icc (0 : Fin (n + 1) → ℝ) 1, fderiv ℝ g (L y) (L (Pi.single i 1)) := by
    rw [← (PiLp.volume_preserving_toLp (Fin (n + 1))).setIntegral_preimage_emb
      (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).measurableEmbedding]
    have : WithLp.toLp 2 ⁻¹' box (n + 1) = pi univ fun i => Ico ((0 : Fin (n + 1) → ℝ) i) ((1 : Fin (n + 1) → ℝ) i) := by
      ext y; simp [box]
    rw [this]
    exact setIntegral_congr_set Measure.univ_pi_Ico_ae_eq_Icc
  have key := integral_divergence_of_hasFDerivAt_off_countable' (0 : Fin (n + 1) → ℝ) 1 zero_le_one
    (fun j y => if j = i then g (L y) else 0)
    (fun j y => if j = i then (fderiv ℝ g (L y)).comp L else 0) ∅ countable_empty
    (fun j => by
      split_ifs
      · exact (hg.continuous.comp L.continuous).continuousOn
      · exact continuousOn_const)
    (fun y _ j => by
      split_ifs
      · exact (hd (L y)).hasFDerivAt.comp y L.hasFDerivAt
      · exact hasFDerivAt_const _ _)
    (by
      refine Continuous.integrableOn_Icc (continuous_finsetSum _ fun j _ => ?_)
      split_ifs
      · exact (hdc.comp L.continuous).clm_apply continuous_const
      · exact continuous_const)
  have face : ∀ y : Fin n → ℝ, g (L (i.insertNth 1 y)) = g (L (i.insertNth 0 y)) := by
    intro y
    rw [← hp (L (i.insertNth 0 y)) i]
    congr 1
    ext j
    refine Fin.succAboveCases i ?_ (fun k => ?_) j <;> simp [hL]
  rw [move]
  have lhs : ∀ y, (∑ j, (if j = i then (fderiv ℝ g (L y)).comp L else 0) (Pi.single j 1)) =
      fderiv ℝ g (L y) (L (Pi.single i 1)) := by
    intro y
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp
  simp_rw [lhs] at key
  rw [key]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : j = i
  · subst hj
    simp [face]
  · simp [hj]

/-- The divergence in coordinates. -/
theorem divergence_eq_sum (v : Space n → Space n) (x : Space n) :
    divergence v x = ∑ i, fderiv ℝ v x (EuclideanSpace.single i 1) i := by
  unfold divergence
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin n) ℝ)]
  simp [EuclideanSpace.inner_single_left]

/-- A periodic field has no net flow out of the box. -/
theorem integral_box_divergence {v : Space n → Space n} (hv : ContDiff ℝ 1 v) (hp : IsOnePeriodic v) :
    ∫ x in box n, divergence v x = 0 := by
  have hc : ∀ i, ContDiff ℝ 1 fun x => v x i := fun i => by fun_prop
  have h : ∀ x i, fderiv ℝ v x (EuclideanSpace.single i 1) i =
      fderiv ℝ (fun y => v y i) x (EuclideanSpace.single i 1) := by
    intro x i
    have := ((EuclideanSpace.proj i : Space n →L[ℝ] ℝ).hasFDerivAt.comp x
      (hv.differentiable one_ne_zero x).hasFDerivAt).fderiv
    exact (congrArg (fun A => A (EuclideanSpace.single i 1)) this).symm
  simp_rw [divergence_eq_sum, h]
  rw [integral_finsetSum _ fun i _ => integrableOn_box
    (((hc i).continuous_fderiv one_ne_zero).clm_apply continuous_const)]
  exact Finset.sum_eq_zero fun i _ => integral_box_fderiv (hc i) (fun x j => by simp only [hp x j]) i

/-- The product rule for the divergence. -/
theorem divergence_smul {φ : Space n → ℝ} {v : Space n → Space n} {x : Space n}
    (hφ : DifferentiableAt ℝ φ x) (hv : DifferentiableAt ℝ v x) :
    divergence (fun y => φ y • v y) x = φ x * divergence v x + fderiv ℝ φ x (v x) := by
  have hx : v x = ∑ i, v x i • EuclideanSpace.single i (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  simp_rw [divergence_eq_sum]
  rw [fderiv_fun_smul hφ hv]
  conv_rhs => rw [hx, map_sum]
  simp [Finset.sum_add_distrib, Finset.mul_sum, mul_comm]

end ClayNavierStokes
