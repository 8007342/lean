import LeanBoard.NS3D.TimeSet

/-!
# `V1`: dimension-free `O(ν)` convergence rate in `L²` as viscosity tends to zero

Given a smooth periodic Euler solution `(v₀, p₀)` on `[0, T]` (`NSOn 0 (Icc 0 T) v₀ p₀`) and any smooth periodic
Navier–Stokes solution `(v, p)` on `[0, T]` with viscosity `nu ≥ 0` (`NSOn nu (Icc 0 T) v p`) starting from the same
initial velocity (`v x 0 = v₀ x 0`), the difference `d = v - v₀` satisfies

  `d/dt ∫_{box n} ‖d‖² ≤ (2 M + 1) ∫_{box n} ‖d‖² + nu² · M_lap`,

where `M` bounds `‖∇ v₀‖` and `M_lap` bounds `∫_{box n} ‖Δ v₀‖²` on `[0, T]`. Grönwall then gives
`∫_{box n} ‖v x t - v₀ x t‖² ≤ C · nu²` with `C` depending only on `(v₀, T)`, in every dimension `n`.
Plan: `plan/ns-after-bkm.md`. Statements: `LeanBoard/Drafts/InviscidLimit.lean`.
-/

open MeasureTheory Set Filter Topology InnerProductSpace ClayNavierStokes LeanBoard.NS3D
open scoped ContDiff Laplacian

namespace LeanBoard.Inviscid

variable {n : ℕ}

private theorem slice_smooth' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : Space n → ℝ → F} {J : Set ℝ} {t : ℝ} (ht : t ∈ J)
    (h : ∀ x, ContDiffWithinAt ℝ ∞ (fun z : Space n × ℝ => u z.1 z.2) (univ ×ˢ J) (x, t)) :
    ContDiff ℝ ∞ (u · t) :=
  contDiffOn_univ.1 fun x _ => ContDiffWithinAt.comp (t := univ ×ˢ J)
    (g := fun z : Space n × ℝ => u z.1 z.2) (f := fun y : Space n => (y, t)) x (h x)
    (contDiff_id.prodMk contDiff_const).contDiffWithinAt fun _ _ => ⟨mem_univ _, ht⟩

private theorem hasDeriv_time' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : Space n → ℝ → F} {J : Set ℝ} {t : ℝ} (ht : t ∈ J) {x : Space n}
    (h : ContDiffWithinAt ℝ ∞ (fun z : Space n × ℝ => u z.1 z.2) (univ ×ˢ J) (x, t)) :
    HasDerivWithinAt (u x ·) (fderivWithin ℝ (fun z : Space n × ℝ => u z.1 z.2) (univ ×ˢ J) (x, t) (0, 1)) J t := by
  have h1 : HasDerivWithinAt (fun s : ℝ => ((x, s) : Space n × ℝ)) (0, 1) J t :=
    (hasDerivWithinAt_const _ _ _).prodMk (hasDerivWithinAt_id _ _)
  exact (h.differentiableWithinAt (by simp)).hasFDerivWithinAt.comp_hasDerivWithinAt t h1
    fun s hs => ⟨mem_univ _, hs⟩

/-- Pointwise energy-derivative inequality for the difference `d = v - v₀` between a viscous solution (`nu ≥ 0`)
and an inviscid Euler solution (`0`) at a single time `t ∈ J`:
`∫ 2 ⟨∂ₜ d, d⟩ ≤ (2 M + 1) ∫ ‖d‖² + nu² ∫ ‖Δ v₀‖²`. -/
theorem inviscid_l2_deriv_le {nu : ℝ} (hnu : 0 ≤ nu) {J : Set ℝ} {t M : ℝ}
    (hu : UniqueDiffWithinAt ℝ J t) (ht : t ∈ J)
    {v v₀ : Space n → ℝ → Space n} {p p₀ : Space n → ℝ → ℝ}
    (hv : NSAt nu J v p t) (hv₀ : NSAt 0 J v₀ p₀ t)
    (hM : ∀ x, ‖fderiv ℝ (v₀ · t) x‖ ≤ M) :
    (∫ x in box n, 2 * inner ℝ (derivWithin (fun s => v x s - v₀ x s) J t) (v x t - v₀ x t)) ≤
      (2 * M + 1) * (∫ x in box n, ‖v x t - v₀ x t‖ ^ 2) +
        nu ^ 2 * (∫ x in box n, ‖Δ (v₀ · t) x‖ ^ 2) := by
  have sv := slice_smooth' ht hv.vel
  have sw := slice_smooth' ht hv₀.vel
  have sp := slice_smooth' ht hv.pre
  have sq := slice_smooth' ht hv₀.pre
  let V : Space n → Space n := (v · t)
  let W : Space n → Space n := (v₀ · t)
  let d : Space n → Space n := fun x => V x - W x
  let r : Space n → ℝ := fun x => p x t - p₀ x t
  have sd : ContDiff ℝ ∞ d := sv.sub sw
  have sr : ContDiff ℝ ∞ r := sp.sub sq
  have dV : ∀ x, DifferentiableAt ℝ V x := fun x => sv.differentiable (by simp) x
  have dW : ∀ x, DifferentiableAt ℝ W x := fun x => sw.differentiable (by simp) x
  have pd : IsOnePeriodic d := fun x i => congrArg₂ (· - ·) (hv.per_v x i) (hv₀.per_v x i)
  have pr : IsOnePeriodic r := fun x i => congrArg₂ (· - ·) (hv.per_p x i) (hv₀.per_p x i)
  have fd : ∀ x, fderiv ℝ d x = fderiv ℝ V x - fderiv ℝ W x := fun x => fderiv_fun_sub (dV x) (dW x)
  have divd : ∀ x, divergence d x = 0 := by
    intro x
    have h1 := hv.div_free x
    have h2 := hv₀.div_free x
    change divergence V x = 0 at h1
    change divergence W x = 0 at h2
    rw [divergence_eq_sum] at h1 h2 ⊢
    simp [fd, Finset.sum_sub_distrib, h1, h2]
  have lapd : ∀ x, Δ d x = Δ V x - Δ W x := fun x =>
    ContDiffAt.laplacian_sub (sv.contDiffAt.of_le (by simp)) (sw.contDiffAt.of_le (by simp))
  have gradr : ∀ x, gradient r x = gradient (p · t) x - gradient (p₀ · t) x := by
    intro x
    simp only [gradient, r]
    rw [fderiv_fun_sub (sp.differentiable (by simp) x) (sq.differentiable (by simp) x), map_sub]
  have hpt : ∀ x, inner ℝ (derivWithin (fun s => v x s - v₀ x s) J t) (d x) =
      nu * inner ℝ (Δ d x) (d x) + nu * inner ℝ (Δ W x) (d x) - inner ℝ (gradient r x) (d x)
        - inner ℝ (fderiv ℝ d x (V x)) (d x) - inner ℝ (fderiv ℝ W x (d x)) (d x) := by
    intro x
    have e1 : derivWithin (fun s => v x s - v₀ x s) J t = derivWithin (v x ·) J t - derivWithin (v₀ x ·) J t :=
      ((hasDeriv_time' ht (hv.vel x)).differentiableWithinAt.hasDerivWithinAt.sub
        (hasDeriv_time' ht (hv₀.vel x)).differentiableWithinAt.hasDerivWithinAt).derivWithin hu
    have e2 := eq_sub_of_add_eq (hv.eqn x)
    have e3 := eq_sub_of_add_eq (hv₀.eqn x)
    have e4 : derivWithin (fun s => v x s - v₀ x s) J t =
        nu • Δ d x + nu • Δ W x - gradient r x - fderiv ℝ d x (V x) - fderiv ℝ W x (d x) := by
      rw [e1, e2, e3, lapd, gradr, fd]
      have hs : ∀ (A B : Space n →L[ℝ] Space n) y, (A - B) y = A y - B y := fun _ _ _ => rfl
      simp only [d, V, W, map_sub, hs, smul_sub, zero_smul]
      abel
    rw [e4]
    simp only [inner_sub_left, inner_add_left, real_inner_smul_left]
  have cd := sd.continuous
  have cLapD : Continuous (Δ d) := by
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis d (EuclideanSpace.basisFun (Fin n) ℝ)]
    exact continuous_finsetSum _ fun i _ =>
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Space n) (Space n) _).continuous.comp
        (sd.continuous_iteratedFDeriv (by simp))
  have cLapW : Continuous (Δ W) := by
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis W (EuclideanSpace.basisFun (Fin n) ℝ)]
    exact continuous_finsetSum _ fun i _ =>
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Space n) (Space n) _).continuous.comp
        (sw.continuous_iteratedFDeriv (by simp))
  have cL : Continuous fun x => inner ℝ (Δ d x) (d x) := cLapD.inner cd
  have cLW : Continuous fun x => inner ℝ (Δ W x) (d x) := cLapW.inner cd
  have cP : Continuous fun x => inner ℝ (gradient r x) (d x) :=
    ((InnerProductSpace.toDual ℝ (Space n)).symm.continuous.comp
      (sr.continuous_fderiv (by simp))).inner cd
  have cT : Continuous fun x => inner ℝ (fderiv ℝ d x (V x)) (d x) :=
    ((sd.continuous_fderiv (by simp)).clm_apply sv.continuous).inner cd
  have cW : Continuous fun x => inner ℝ (fderiv ℝ W x (d x)) (d x) :=
    ((sw.continuous_fderiv (by simp)).clm_apply cd).inner cd
  have iL := integral_box_viscous (sd.of_le (by simp)) pd
  have iP := integral_box_pressure (sr.of_le (by simp)) (sd.of_le (by simp)) pr pd divd
  have iT := integral_box_transport (sv.of_le (by simp)) (sd.of_le (by simp)) hv.per_v pd hv.div_free
  have iW : -(∫ x in box n, inner ℝ (fderiv ℝ W x (d x)) (d x)) ≤ M * ∫ x in box n, ‖d x‖ ^ 2 := by
    rw [← integral_neg, ← integral_const_mul]
    refine integral_mono (integrableOn_box cW.neg) (integrableOn_box (by fun_prop)) fun x => ?_
    calc -inner ℝ (fderiv ℝ W x (d x)) (d x) ≤ ‖fderiv ℝ W x (d x)‖ * ‖d x‖ :=
          (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
      _ ≤ (M * ‖d x‖) * ‖d x‖ := by
          gcongr
          exact (fderiv ℝ W x).le_of_opNorm_le (hM x) _
      _ = M * ‖d x‖ ^ 2 := by ring
  have iLW : 2 * (nu * ∫ x in box n, inner ℝ (Δ W x) (d x)) ≤
      (∫ x in box n, ‖d x‖ ^ 2) + nu ^ 2 * (∫ x in box n, ‖Δ W x‖ ^ 2) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (integrableOn_box (by fun_prop)) (integrableOn_box (by fun_prop))]
    refine integral_mono (integrableOn_box (by fun_prop)) (integrableOn_box (by fun_prop)) fun x => ?_
    have hcs : inner ℝ (Δ W x) (d x) ≤ ‖Δ W x‖ * ‖d x‖ :=
      (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    have hsq := sq_nonneg (‖d x‖ - nu * ‖Δ W x‖)
    nlinarith
  change (∫ x in box n, 2 * inner ℝ (derivWithin (fun s => v x s - v₀ x s) J t) (d x)) ≤
    (2 * M + 1) * (∫ x in box n, ‖d x‖ ^ 2) + nu ^ 2 * (∫ x in box n, ‖Δ W x‖ ^ 2)
  simp_rw [hpt]
  have iN := integrableOn_box (cL.const_mul nu)
  have iNW := integrableOn_box (cLW.const_mul nu)
  have i0 : IntegrableOn (fun x => nu * inner ℝ (Δ d x) (d x) + nu * inner ℝ (Δ W x) (d x)) (box n) := iN.add iNW
  have i1 : IntegrableOn (fun x => nu * inner ℝ (Δ d x) (d x) + nu * inner ℝ (Δ W x) (d x)
      - inner ℝ (gradient r x) (d x)) (box n) := i0.sub (integrableOn_box cP)
  have i2 : IntegrableOn (fun x => nu * inner ℝ (Δ d x) (d x) + nu * inner ℝ (Δ W x) (d x)
      - inner ℝ (gradient r x) (d x) - inner ℝ (fderiv ℝ d x (V x)) (d x)) (box n) := i1.sub (integrableOn_box cT)
  rw [integral_const_mul, integral_sub i2 (integrableOn_box cW), integral_sub i1 (integrableOn_box cT),
    integral_sub i0 (integrableOn_box cP), integral_add iN iNW, integral_const_mul, integral_const_mul, iP, iT]
  nlinarith [mul_nonneg hnu (neg_nonneg.2 iL)]

/-- On `[0, T]` the squared `L²` norm of the spatial Laplacian of a smooth field is bounded. -/
theorem exists_laplacian_l2_bound_Icc {T : ℝ} (hT : 0 < T) {v : Space n → ℝ → Space n}
    (hv : ContDiffOn ℝ ∞ (fun z : Space n × ℝ => v z.1 z.2) (univ ×ˢ Icc 0 T)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc 0 T, (∫ x in box n, ‖Δ (v · t) x‖ ^ 2) ≤ L := by
  have hU : UniqueDiffOn ℝ ((univ : Set (Space n)) ×ˢ Icc (0 : ℝ) T) := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)
  have h2 : ContinuousOn (iteratedFDerivWithin ℝ 2 (fun z : Space n × ℝ => v z.1 z.2) (univ ×ˢ Icc 0 T))
      (cube n ×ˢ Icc 0 T) :=
    (hv.continuousOn_iteratedFDerivWithin (m := 2) (by simp) hU).mono (prod_mono (subset_univ _) subset_rfl)
  obtain ⟨B, hB⟩ := ((isCompact_cube (n := n)).prod isCompact_Icc).exists_bound_of_continuousOn h2
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB ((0 : Space n), (0 : ℝ)) ⟨fun i => by simp, ⟨le_rfl, hT.le⟩⟩)
  refine ⟨∫ _x in box n, ((n : ℝ) * B) ^ 2, integral_nonneg fun _ => sq_nonneg _, fun t ht => ?_⟩
  have sv := slice_smooth' ht fun x => hv (x, t) ⟨mem_univ _, ht⟩
  have cLap : Continuous (Δ (v · t)) := by
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis (v · t) (EuclideanSpace.basisFun (Fin n) ℝ)]
    exact continuous_finsetSum _ fun i _ =>
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Space n) (Space n) _).continuous.comp
        (sv.continuous_iteratedFDeriv (by simp))
  have hpt : ∀ x ∈ box n, ‖Δ (v · t) x‖ ^ 2 ≤ ((n : ℝ) * B) ^ 2 := by
    intro x hx
    have hnorm : ‖Δ (v · t) x‖ ≤ (n : ℝ) * B := by
      rw [laplacian_eq_iteratedFDeriv_orthonormalBasis (v · t) (EuclideanSpace.basisFun (Fin n) ℝ)]
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ i : Fin n,
          ‖iteratedFDeriv ℝ 2 (v · t) x ![EuclideanSpace.basisFun (Fin n) ℝ i, EuclideanSpace.basisFun (Fin n) ℝ i]‖ ≤
            B := by
        intro i
        let e : Space n := EuclideanSpace.basisFun (Fin n) ℝ i
        let emb : Space n →L[ℝ] Space n × ℝ := ContinuousLinearMap.inl ℝ (Space n) ℝ
        have heq : iteratedFDeriv ℝ 2 (v · t) x ![e, e] =
            iteratedFDerivWithin ℝ 2 (fun z : Space n × ℝ => v z.1 z.2) (univ ×ˢ Icc 0 T) (x, t)
              ![(e, (0 : ℝ)), (e, (0 : ℝ))] := by
          have hf1 : ∀ y, fderiv ℝ (v · t) y e =
              fderivWithin ℝ (fun z : Space n × ℝ => v z.1 z.2) (univ ×ˢ Icc 0 T) (y, t) (e, 0) := by
            intro y
            have h1 : HasFDerivWithinAt (fun w : Space n => ((w, t) : Space n × ℝ)) emb univ y :=
              (hasFDerivAt_prodMk_left y t).hasFDerivWithinAt
            have h2 := hasFDerivWithinAt_univ.1 (HasFDerivWithinAt.comp (t := univ ×ˢ Icc 0 T)
              (g := fun z : Space n × ℝ => v z.1 z.2) (f := fun w : Space n => (w, t)) y
              ((hv (y, t) ⟨mem_univ _, ht⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt h1
              fun w _ => ⟨mem_univ _, ht⟩)
            simpa [emb, Function.comp_def] using congrArg (fun L => L e) h2.fderiv
          have h1eq : iteratedFDeriv ℝ 2 (v · t) x ![e, e] = fderiv ℝ (fun y => fderiv ℝ (v · t) y e) x e := by
            rw [iteratedFDeriv_two_apply]
            have hdif : DifferentiableAt ℝ (fderiv ℝ (v · t)) x :=
              (sv.fderiv_right (m := 1) (by simp)).differentiable (by simp) x
            have hclm := hdif.hasFDerivAt.clm_apply (hasFDerivAt_const e x)
            simpa using congrArg (fun L => L e) hclm.fderiv.symm
          have h2eq : iteratedFDerivWithin ℝ 2 (fun z : Space n × ℝ => v z.1 z.2) (univ ×ˢ Icc 0 T) (x, t)
              ![(e, (0 : ℝ)), (e, (0 : ℝ))] =
              fderivWithin ℝ (fun z => fderivWithin ℝ (fun w : Space n × ℝ => v w.1 w.2) (univ ×ˢ Icc 0 T) z (e, 0))
                (univ ×ˢ Icc 0 T) (x, t) (e, 0) := by
            rw [iteratedFDerivWithin_two_apply _ hU ⟨mem_univ _, ht⟩]
            have hdif : DifferentiableWithinAt ℝ
                (fderivWithin ℝ (fun w : Space n × ℝ => v w.1 w.2) (univ ×ˢ Icc 0 T))
                (univ ×ˢ Icc 0 T) (x, t) :=
              ((hv.fderivWithin hU (m := 1) (by simp)) (x, t) ⟨mem_univ _, ht⟩).differentiableWithinAt (by simp)
            have hclm := hdif.hasFDerivWithinAt.clm_apply (hasFDerivWithinAt_const (e, (0 : ℝ)) (x, t) _)
            simpa using congrArg (fun L => L (e, 0)) (hclm.fderivWithin (hU (x, t) ⟨mem_univ _, ht⟩)).symm
          rw [h1eq, h2eq]
          simp_rw [hf1]
          have h1 : HasFDerivWithinAt (fun w : Space n => ((w, t) : Space n × ℝ)) emb univ x :=
            (hasFDerivAt_prodMk_left x t).hasFDerivWithinAt
          have hdif : DifferentiableWithinAt ℝ
              (fun z => fderivWithin ℝ (fun w : Space n × ℝ => v w.1 w.2) (univ ×ˢ Icc 0 T) z (e, 0))
              (univ ×ˢ Icc 0 T) (x, t) :=
            (((hv.fderivWithin hU (m := 1) (by simp)) (x, t) ⟨mem_univ _, ht⟩).differentiableWithinAt
              (by simp)).clm_apply (differentiableWithinAt_const _)
          have hcomp2 := hasFDerivWithinAt_univ.1 (HasFDerivWithinAt.comp (t := univ ×ˢ Icc 0 T)
            (g := fun z => fderivWithin ℝ (fun w : Space n × ℝ => v w.1 w.2) (univ ×ˢ Icc 0 T) z (e, 0))
            (f := fun w : Space n => (w, t)) x hdif.hasFDerivWithinAt h1 fun w _ => ⟨mem_univ _, ht⟩)
          simpa [emb, Function.comp_def] using congrArg (fun L => L e) hcomp2.fderiv
        rw [heq]
        have hle := ContinuousMultilinearMap.le_opNorm
          (iteratedFDerivWithin ℝ 2 (fun z : Space n × ℝ => v z.1 z.2) (univ ×ˢ Icc 0 T) (x, t))
          ![(e, (0 : ℝ)), (e, (0 : ℝ))]
        have he1 : ‖((e, (0 : ℝ)) : Space n × ℝ)‖ = 1 := by
          simp [e, Prod.norm_def]
        refine hle.trans ?_
        simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, he1, mul_one]
        exact hB (x, t) ⟨box_subset_cube hx, ht⟩
      calc ∑ i : Fin n, ‖iteratedFDeriv ℝ 2 (v · t) x
              ![EuclideanSpace.basisFun (Fin n) ℝ i, EuclideanSpace.basisFun (Fin n) ℝ i]‖
          ≤ ∑ _i : Fin n, B := Finset.sum_le_sum fun i _ => hterm i
        _ = (n : ℝ) * B := by simp
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  exact setIntegral_mono_on (integrableOn_box (cLap.norm.pow 2)) (integrableOn_box continuous_const)
    measurableSet_box hpt

/-- **V1.** Dimension-free `O(ν)` rate in `L²` on any `[0, T]`: given a smooth periodic Euler solution `(v₀, p₀)` on
`[0, T]`, there is a constant `C ≥ 0` depending only on `(v₀, T)` such that every smooth periodic solution `(v, p)` of
viscosity `nu ≥ 0` starting from the same velocity satisfies `∫_{box n} ‖v x t - v₀ x t‖² ≤ C * nu²`. -/
theorem inviscid_l2_rate {n : ℕ} {T : ℝ} (hT : 0 < T)
    {v₀ : Space n → ℝ → Space n} {p₀ : Space n → ℝ → ℝ} (hv₀ : NSOn 0 (Icc 0 T) v₀ p₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {nu : ℝ}, 0 ≤ nu → ∀ {v : Space n → ℝ → Space n} {p : Space n → ℝ → ℝ},
      NSOn nu (Icc 0 T) v p → (∀ x, v x 0 = v₀ x 0) →
      ∀ t ∈ Icc 0 T, (∫ x in box n, ‖v x t - v₀ x t‖ ^ 2) ≤ C * nu ^ 2 := by
  have sw : ContDiffOn ℝ ∞ (fun z : Space n × ℝ => v₀ z.1 z.2) (univ ×ˢ Icc 0 T) :=
    fun z hz => (hv₀ z.2 hz.2).vel z.1
  obtain ⟨M0, hM0⟩ := exists_fderiv_bound_Icc hT sw fun s hs => (hv₀ s hs).per_v
  let M : ℝ := max M0 0
  have hM : ∀ t ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (v₀ · t) x‖ ≤ M := fun t ht x => (hM0 t ht x).trans (le_max_left _ _)
  have hM_nonneg : 0 ≤ M := le_max_right _ _
  obtain ⟨L, hL0, hL⟩ := exists_laplacian_l2_bound_Icc hT sw
  let K : ℝ := 2 * M + 1
  have hKpos : 0 < K := by positivity
  let C : ℝ := (L / K) * Real.exp (K * T)
  have hC0 : 0 ≤ C := by positivity
  refine ⟨C, hC0, fun {nu} hnu {v} {p} hv h0 t ht => ?_⟩
  have sv : ContDiffOn ℝ ∞ (fun z : Space n × ℝ => v z.1 z.2) (univ ×ˢ Icc 0 T) :=
    fun z hz => (hv z.2 hz.2).vel z.1
  have hder := fun s hs => hasDerivWithinAt_energy_Icc (t := s) (d := fun x s => v x s - v₀ x s) hT (sv.sub sw) hs
  have hE0 : (∫ x in box n, ‖v x 0 - v₀ x 0‖ ^ 2) = 0 := by simp [h0]
  have hle : ∀ s ∈ Ico (0 : ℝ) T,
      (∫ x in box n, 2 * inner ℝ (derivWithin (fun r => v x r - v₀ x r) (Icc 0 T) s) (v x s - v₀ x s)) ≤
        K * (∫ x in box n, ‖v x s - v₀ x s‖ ^ 2) + nu ^ 2 * L := by
    intro s hs
    have hs' := Ico_subset_Icc_self hs
    have h1 := inviscid_l2_deriv_le hnu (uniqueDiffOn_Icc hT s hs') hs' (hv s hs') (hv₀ s hs') (hM s hs')
    have h2 : nu ^ 2 * (∫ x in box n, ‖Δ (v₀ · s) x‖ ^ 2) ≤ nu ^ 2 * L :=
      mul_le_mul_of_nonneg_left (hL s hs') (sq_nonneg nu)
    linarith
  have hg := le_gronwallBound_of_liminf_deriv_right_le
    (f := fun s => ∫ x in box n, ‖v x s - v₀ x s‖ ^ 2)
    (δ := 0) (K := K) (ε := nu ^ 2 * L) (a := 0) (b := T)
    (fun s hs => (hder s hs).continuousWithinAt)
    (fun s hs r hr => ((hder s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hs)).liminf_right_slope_le hr)
    hE0.le hle t ht
  refine hg.trans ?_
  simp only [gronwallBound, hKpos.ne', ↓reduceIte]
  have hexp : Real.exp (K * (t - 0)) - 1 ≤ Real.exp (K * T) := by
    have h1 : Real.exp (K * (t - 0)) ≤ Real.exp (K * T) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [ht.2]) hKpos.le)
    linarith
  have hdiv : 0 ≤ nu ^ 2 * L / K := by positivity
  calc 0 * Real.exp (K * (t - 0)) + nu ^ 2 * L / K * (Real.exp (K * (t - 0)) - 1)
      = (nu ^ 2 * L / K) * (Real.exp (K * (t - 0)) - 1) := by ring
    _ ≤ (nu ^ 2 * L / K) * Real.exp (K * T) := mul_le_mul_of_nonneg_left hexp hdiv
    _ = C * nu ^ 2 := by simp only [C]; ring

end LeanBoard.Inviscid
