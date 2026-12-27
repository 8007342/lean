import LeanBoard.Defs.PeriodicSolutionOn
import LeanBoard.Proofs.PeriodicUniqueness.Basic
import LeanBoard.Proofs.PeriodicUniqueness.Transport
import LeanBoard.Proofs.PeriodicUniqueness.Pressure
import LeanBoard.Proofs.PeriodicUniqueness.Viscous
import LeanBoard.Proofs.PeriodicUniqueness.EnergyDeriv
import LeanBoard.Proofs.PeriodicUniqueness.GradientBound

/-!
# Row D: a small change at the start stays small up to time `T`

For any dimension `n : ℕ`, any viscosity `ν ≥ 0`, any common force `f`, and any two
smooth periodic solutions `(v, p)` and `(w, q)` on `[0, T]` with starting flows `u₀` and `w₀`:
if `‖fderiv ℝ (w · t) x‖ ≤ G` everywhere on `[0, T]`, then the squared `L²` distance grows
by at most `exp (2 * G * t)`:

  `∫_{box n} ‖v x t - w x t‖² ≤ exp (2 * G * t) * ∫_{box n} ‖u₀ x - w₀ x‖²`

for all `t ∈ [0, T]`. Unlike the certificate bound (`Certificate/Theorem.lean`), this requires
no smallness threshold on the initial difference (no `16 ν²`), holds in every dimension,
and covers both Navier–Stokes (`ν > 0`) and Euler (`ν = 0`).

See `LeanBoard/Stability/Test.lean` for a non-vacuous `ν = 0` test showing both that the
theorem applies and that an arbitrarily small initial drift `a` grows to an `O(1)` separation.
-/

open ContDiff Set InnerProductSpace MeasureTheory ClayNavierStokes
open scoped Laplacian

namespace LeanBoard.Stability

variable {n : ℕ}

/-! ### Grönwall bound with arbitrary initial value `E 0` -/

/-- If `E' ≤ K * E` on `[0, T]` and `E` has right derivative `E'` on `[0, T]`, then
`E t ≤ exp (K * t) * E 0` for all `t ∈ [0, T]`. -/
theorem gronwall_exp_le {E E' : ℝ → ℝ} {K T : ℝ}
    (hE : ∀ t ∈ Icc 0 T, HasDerivWithinAt E (E' t) (Icc 0 T) t)
    (hle : ∀ t ∈ Icc 0 T, E' t ≤ K * E t) :
    ∀ t ∈ Icc 0 T, E t ≤ Real.exp (K * t) * E 0 := by
  intro t ht
  have h := le_gronwallBound_of_liminf_deriv_right_le (f := E) (f' := E') (δ := E 0) (K := K) (ε := 0)
    (a := 0) (b := T)
    (fun s hs => (hE s hs).continuousWithinAt)
    (fun s hs r hr => by
      have h1 : HasDerivWithinAt E (E' s) (Icc s T) s :=
        (hE s ⟨hs.1, hs.2.le⟩).mono (Icc_subset_Icc_left hs.1)
      have h2 : HasDerivWithinAt E (E' s) (Ici s) s :=
        h1.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hs.2)
      exact h2.liminf_right_slope_le hr)
    le_rfl
    (fun s hs => by simpa using hle s ⟨hs.1, hs.2.le⟩)
    t ht
  have hgb : gronwallBound (E 0) K 0 (t - 0) = E 0 * Real.exp (K * t) := by
    simp [gronwallBound_ε0]
  linarith

/-! ### Difference energy derivative on any time set `J` -/

/-- Leibniz rule for `s ↦ ∫_{box n} ‖d x s‖²` on `Icc 0 T` (`0 < T`). -/
private theorem hasDerivWithinAt_energy_Icc_n {T : ℝ} (hT : 0 < T) {d : Space n → ℝ → Space n}
    (hd : ContDiffOn ℝ ∞ (↿d) (univ ×ˢ Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s => ∫ x in box n, ‖d x s‖ ^ 2)
      (∫ x in box n, 2 * inner ℝ (derivWithin (d x ·) (Icc 0 T) t) (d x t)) (Icc 0 T) t := by
  have hdom : UniqueDiffOn ℝ (univ ×ˢ Icc 0 T : Set (Space n × ℝ)) :=
    uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)
  let D : Space n × ℝ → Space n := fun z => fderivWithin ℝ (↿d) (univ ×ˢ Icc 0 T) z (0, 1)
  let G : Space n × ℝ → ℝ := fun z => 2 * inner ℝ (D z) (d z.1 z.2)
  have hD : ContinuousOn D (univ ×ˢ Icc 0 T) :=
    (hd.continuousOn_fderivWithin hdom (by simp)).clm_apply continuousOn_const
  have hG : ContinuousOn G (univ ×ˢ Icc 0 T) := continuousOn_const.mul (hD.inner hd.continuousOn)
  have hdt : ∀ x, ∀ s ∈ Icc 0 T, HasDerivWithinAt (d x ·) (D (x, s)) (Icc 0 T) s := fun x s hs =>
    (hd.differentiableOn (by simp) (x, s) ⟨mem_univ _, hs⟩).hasFDerivWithinAt.comp_hasDerivWithinAt
      s ((hasDerivWithinAt_const s (Icc 0 T) x).prodMk (hasDerivWithinAt_id s (Icc 0 T)))
      (fun r hr => ⟨mem_univ _, hr⟩)
  have hder : ∀ x, ∀ s ∈ Icc 0 T, HasDerivWithinAt (fun r => ‖d x r‖ ^ 2) (G (x, s)) (Icc 0 T) s := by
    intro x s hs
    have h := (hdt x s hs).norm_sq
    rwa [real_inner_comm] at h
  have hdw : ∀ x, derivWithin (d x ·) (Icc 0 T) t = D (x, t) := fun x =>
    (hdt x t ht).derivWithin (uniqueDiffOn_Icc hT t ht)
  have hsq : ∀ s ∈ Icc 0 T, Continuous fun x => ‖d x s‖ ^ 2 := fun s hs =>
    (contDiffOn_univ.1 (hd.comp (t := univ ×ˢ Icc 0 T)
      (contDiff_id.prodMk contDiff_const).contDiffOn fun x _ => ⟨mem_univ _, hs⟩)).continuous.norm.pow 2
  obtain ⟨C, hC⟩ := (isCompact_cube.prod isCompact_Icc).exists_bound_of_continuousOn
    (hG.mono (prod_mono_left (subset_univ (cube n))))
  simp_rw [hdw]
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hev : ∀ᶠ s in nhdsWithin t (Icc 0 T \ {t}), s ∈ Icc 0 T ∧ s ≠ t := self_mem_nhdsWithin
  have main : Filter.Tendsto (fun s => ∫ x in box n, slope (fun r => ‖d x r‖ ^ 2) t s)
      (nhdsWithin t (Icc 0 T \ {t})) (nhds (∫ x in box n, G (x, t))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => C) ?_ ?_
      (integrableOn_box continuous_const) ?_
    · filter_upwards [hev] with s hs
      simp_rw [slope_def_field]
      exact (((hsq s hs.1).sub (hsq t ht)).div_const _).aestronglyMeasurable
    · filter_upwards [hev] with s hs
      refine (ae_restrict_iff' measurableSet_box).2 (.of_forall fun x hx => ?_)
      have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Icc 0 T)
        (f := fun r => ‖d x r‖ ^ 2) (f' := fun r => G (x, r))
        (fun r hr => hder x r hr)
        (fun r hr => hC (x, r) ⟨box_subset_cube hx, hr⟩) (convex_Icc _ _) ht hs.1
      rw [slope_def_field, norm_div, div_le_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 hs.2))]
      exact hm
    · exact .of_forall fun x => hasDerivWithinAt_iff_tendsto_slope.1 (hder x t ht)
  refine main.congr' ?_
  filter_upwards [hev] with s hs
  simp_rw [slope_def_field]
  rw [integral_div, integral_sub (integrableOn_box (hsq s hs.1)) (integrableOn_box (hsq t ht))]

/-- Core single-time estimate for the difference of two smooth periodic solutions with the same
viscosity `ν ≥ 0` and same force `f`, without requiring the same initial data. -/
theorem energy_deriv_le_of_diff {nu : ℝ} (hnu : 0 ≤ nu) {T : ℝ} (hT : 0 < T)
    {f v w : Space n → ℝ → Space n} {p q : Space n → ℝ → ℝ}
    (hv_smooth : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Icc 0 T))
    (hw_smooth : ContDiffOn ℝ ∞ (↿w) (univ ×ˢ Icc 0 T))
    (hp_smooth : ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Icc 0 T))
    (hq_smooth : ContDiffOn ℝ ∞ (↿q) (univ ×ˢ Icc 0 T))
    {t G : ℝ} (ht : t ∈ Icc 0 T)
    (pv : IsOnePeriodic (v · t)) (pw : IsOnePeriodic (w · t))
    (pp : IsOnePeriodic (p · t)) (pq : IsOnePeriodic (q · t))
    (dv : ∀ x, divergence (v · t) x = 0) (dw : ∀ x, divergence (w · t) x = 0)
    (ev : ∀ x, derivWithin (v x ·) (Icc 0 T) t + fderiv ℝ (v · t) x (v x t) =
      nu • Δ (v · t) x - gradient (p · t) x + f x t)
    (ew : ∀ x, derivWithin (w x ·) (Icc 0 T) t + fderiv ℝ (w · t) x (w x t) =
      nu • Δ (w · t) x - gradient (q · t) x + f x t)
    (hG : ∀ x, ‖fderiv ℝ (w · t) x‖ ≤ G) :
    (∫ x in box n, 2 * inner ℝ (derivWithin (fun s => v x s - w x s) (Icc 0 T) t) (v x t - w x t)) ≤
      2 * G * ∫ x in box n, ‖v x t - w x t‖ ^ 2 := by
  have sv : ContDiff ℝ ∞ (v · t) :=
    contDiffOn_univ.1 (hv_smooth.comp (t := univ ×ˢ Icc 0 T)
      (contDiff_id.prodMk contDiff_const).contDiffOn fun x _ => ⟨mem_univ _, ht⟩)
  have sw : ContDiff ℝ ∞ (w · t) :=
    contDiffOn_univ.1 (hw_smooth.comp (t := univ ×ˢ Icc 0 T)
      (contDiff_id.prodMk contDiff_const).contDiffOn fun x _ => ⟨mem_univ _, ht⟩)
  have sp : ContDiff ℝ ∞ (p · t) :=
    contDiffOn_univ.1 (hp_smooth.comp (t := univ ×ˢ Icc 0 T)
      (contDiff_id.prodMk contDiff_const).contDiffOn fun x _ => ⟨mem_univ _, ht⟩)
  have sq : ContDiff ℝ ∞ (q · t) :=
    contDiffOn_univ.1 (hq_smooth.comp (t := univ ×ˢ Icc 0 T)
      (contDiff_id.prodMk contDiff_const).contDiffOn fun x _ => ⟨mem_univ _, ht⟩)
  let V : Space n → Space n := (v · t)
  let W : Space n → Space n := (w · t)
  let d : Space n → Space n := fun x => V x - W x
  let r : Space n → ℝ := fun x => p x t - q x t
  have sd : ContDiff ℝ ∞ d := sv.sub sw
  have sr : ContDiff ℝ ∞ r := sp.sub sq
  have dV : ∀ x, DifferentiableAt ℝ V x := fun x => sv.differentiable (by simp) x
  have dW : ∀ x, DifferentiableAt ℝ W x := fun x => sw.differentiable (by simp) x
  have pd : IsOnePeriodic d := fun x i => congrArg₂ (· - ·) (pv x i) (pw x i)
  have pr : IsOnePeriodic r := fun x i => congrArg₂ (· - ·) (pp x i) (pq x i)
  have fd : ∀ x, fderiv ℝ d x = fderiv ℝ V x - fderiv ℝ W x := fun x => fderiv_fun_sub (dV x) (dW x)
  have divd : ∀ x, divergence d x = 0 := by
    intro x
    have h1 := dv x; have h2 := dw x
    change divergence V x = 0 at h1
    change divergence W x = 0 at h2
    rw [divergence_eq_sum] at h1 h2 ⊢
    simp [fd, Finset.sum_sub_distrib, h1, h2]
  have lapd : ∀ x, Δ d x = Δ V x - Δ W x := fun x =>
    ContDiffAt.laplacian_sub (sv.contDiffAt.of_le (by simp)) (sw.contDiffAt.of_le (by simp))
  have gradr : ∀ x, gradient r x = gradient (p · t) x - gradient (q · t) x := by
    intro x
    simp only [gradient, r]
    rw [fderiv_fun_sub (sp.differentiable (by simp) x) (sq.differentiable (by simp) x), map_sub]
  have hpt : ∀ x, inner ℝ (derivWithin (fun s => v x s - w x s) (Icc 0 T) t) (d x) =
      nu * inner ℝ (Δ d x) (d x) - inner ℝ (gradient r x) (d x) - inner ℝ (fderiv ℝ d x (V x)) (d x)
        - inner ℝ (fderiv ℝ W x (d x)) (d x) := by
    intro x
    have hu := uniqueDiffOn_Icc hT t ht
    have hv_t : ContDiffOn ℝ ∞ (v x ·) (Icc 0 T) :=
      hv_smooth.comp (t := univ ×ˢ Icc 0 T) (contDiff_const.prodMk contDiff_id).contDiffOn
        fun s hs => ⟨mem_univ _, hs⟩
    have hw_t : ContDiffOn ℝ ∞ (w x ·) (Icc 0 T) :=
      hw_smooth.comp (t := univ ×ˢ Icc 0 T) (contDiff_const.prodMk contDiff_id).contDiffOn
        fun s hs => ⟨mem_univ _, hs⟩
    have e1 : derivWithin (fun s => v x s - w x s) (Icc 0 T) t =
        derivWithin (v x ·) (Icc 0 T) t - derivWithin (w x ·) (Icc 0 T) t :=
      ((hv_t.differentiableOn (by simp) t ht).hasDerivWithinAt.sub
        (hw_t.differentiableOn (by simp) t ht).hasDerivWithinAt).derivWithin hu
    have e2 := eq_sub_of_add_eq (ev x)
    have e3 := eq_sub_of_add_eq (ew x)
    have e4 : derivWithin (fun s => v x s - w x s) (Icc 0 T) t =
        nu • Δ d x - gradient r x - fderiv ℝ d x (V x) - fderiv ℝ W x (d x) := by
      rw [e1, e2, e3, lapd, gradr, fd]
      have hs : ∀ (A B : Space n →L[ℝ] Space n) y, (A - B) y = A y - B y := fun _ _ _ => rfl
      simp only [d, V, W, map_sub, hs, smul_sub]
      abel
    rw [e4]
    simp only [inner_sub_left, real_inner_smul_left]
  have cd := sd.continuous
  have cL : Continuous fun x => inner ℝ (Δ d x) (d x) := by
    have : Continuous (Δ d) := by
      rw [laplacian_eq_iteratedFDeriv_orthonormalBasis d (EuclideanSpace.basisFun (Fin n) ℝ)]
      exact continuous_finsetSum _ fun i _ =>
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Space n) (Space n) _).continuous.comp
          (sd.continuous_iteratedFDeriv (by simp))
    exact this.inner cd
  have cP : Continuous fun x => inner ℝ (gradient r x) (d x) :=
    ((InnerProductSpace.toDual ℝ (Space n)).symm.continuous.comp
      (sr.continuous_fderiv (by simp))).inner cd
  have cT : Continuous fun x => inner ℝ (fderiv ℝ d x (V x)) (d x) :=
    ((sd.continuous_fderiv (by simp)).clm_apply sv.continuous).inner cd
  have cW : Continuous fun x => inner ℝ (fderiv ℝ W x (d x)) (d x) :=
    ((sw.continuous_fderiv (by simp)).clm_apply cd).inner cd
  have iL := integral_box_viscous (sd.of_le (by simp)) pd
  have iP := integral_box_pressure (sr.of_le (by simp)) (sd.of_le (by simp)) pr pd divd
  have iT := integral_box_transport (sv.of_le (by simp)) (sd.of_le (by simp)) pv pd dv
  have iW : -(∫ x in box n, inner ℝ (fderiv ℝ W x (d x)) (d x)) ≤ G * ∫ x in box n, ‖d x‖ ^ 2 := by
    rw [← integral_neg, ← integral_const_mul]
    refine integral_mono (integrableOn_box cW.neg) (integrableOn_box (by fun_prop)) fun x => ?_
    calc -inner ℝ (fderiv ℝ W x (d x)) (d x) ≤ ‖fderiv ℝ W x (d x)‖ * ‖d x‖ :=
          (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
      _ ≤ (G * ‖d x‖) * ‖d x‖ := by
          gcongr
          exact (fderiv ℝ W x).le_of_opNorm_le (hG x) _
      _ = G * ‖d x‖ ^ 2 := by ring
  change (∫ x in box n, 2 * inner ℝ (derivWithin (fun s => v x s - w x s) (Icc 0 T) t) (d x)) ≤
    2 * G * ∫ x in box n, ‖d x‖ ^ 2
  simp_rw [hpt]
  have iN := integrableOn_box (cL.const_mul nu)
  have i1 : IntegrableOn (fun x => nu * inner ℝ (Δ d x) (d x) - inner ℝ (gradient r x) (d x)) (box n) :=
    iN.sub (integrableOn_box cP)
  have i2 : IntegrableOn (fun x => nu * inner ℝ (Δ d x) (d x) - inner ℝ (gradient r x) (d x)
      - inner ℝ (fderiv ℝ d x (V x)) (d x)) (box n) := i1.sub (integrableOn_box cT)
  rw [integral_const_mul, integral_sub i2 (integrableOn_box cW), integral_sub i1 (integrableOn_box cT),
    integral_sub iN (integrableOn_box cP), integral_const_mul, iP, iT]
  nlinarith [mul_nonneg hnu (neg_nonneg.2 iL)]

/-! ### Main continuous-dependence theorems -/

/-- **Row D (finite interval `[0, T]`, unforced, any dimension `n`, any `ν ≥ 0`):**
the squared `L²` distance between any two smooth periodic solutions grows by at most `exp (2 * G * t)`,
where `G` bounds `‖∇w‖` on `[0, T]`. No smallness restriction on the initial difference. -/
theorem continuous_dep_periodicOn {nu T G : ℝ} (hnu : 0 ≤ nu) (hT : 0 < T)
    {u₀ w₀ : Space n → Space n} {v w : Space n → ℝ → Space n} {p q : Space n → ℝ → ℝ}
    (hv : PeriodicSolutionOn (Icc 0 T) nu u₀ v p)
    (hw : PeriodicSolutionOn (Icc 0 T) nu w₀ w q)
    (hG : ∀ t ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (w · t) x‖ ≤ G) :
    ∀ t ∈ Icc 0 T,
      ∫ x in {x : Space n | ∀ i, x i ∈ Set.Ico (0 : ℝ) 1}, ‖v x t - w x t‖ ^ 2 ≤
        Real.exp (2 * G * t) *
          ∫ x in {x : Space n | ∀ i, x i ∈ Set.Ico (0 : ℝ) 1}, ‖u₀ x - w₀ x‖ ^ 2 := by
  let d : Space n → ℝ → Space n := fun x s => v x s - w x s
  have hd : ContDiffOn ℝ ∞ (↿d) (univ ×ˢ Icc 0 T) := hv.velocity_smooth.sub hw.velocity_smooth
  let E : ℝ → ℝ := fun s => ∫ x in box n, ‖d x s‖ ^ 2
  let E' : ℝ → ℝ := fun s => ∫ x in box n, 2 * inner ℝ (derivWithin (d x ·) (Icc 0 T) s) (d x s)
  have hdE : ∀ s ∈ Icc 0 T, HasDerivWithinAt E (E' s) (Icc 0 T) s :=
    fun s hs => hasDerivWithinAt_energy_Icc_n hT hd hs
  have hle : ∀ s ∈ Icc 0 T, E' s ≤ 2 * G * E s := fun s hs =>
    energy_deriv_le_of_diff (f := fun _ _ => 0) hnu hT hv.velocity_smooth hw.velocity_smooth
      hv.pressure_smooth hw.pressure_smooth hs
      (hv.isOnePeriodic_velocity s hs) (hw.isOnePeriodic_velocity s hs)
      (hv.isOnePeriodic_pressure s hs) (hw.isOnePeriodic_pressure s hs)
      (fun x => hv.div_free x s hs) (fun x => hw.div_free x s hs)
      (fun x => by simpa using hv.navier_stokes x s hs)
      (fun x => by simpa using hw.navier_stokes x s hs)
      (hG s hs)
  have h0 : E 0 = ∫ x in box n, ‖u₀ x - w₀ x‖ ^ 2 := by
    simp [E, d, hv.initial_condition, hw.initial_condition]
  intro t ht
  have h := gronwall_exp_le hdE hle t ht
  rw [h0] at h
  exact h

/-- **Row D (global, with any common force `f`, any dimension `n`, any `ν ≥ 0`):**
the squared `L²` distance between any two global smooth periodic solutions grows by at most
`exp (2 * G * t)` on `[0, T]`. -/
theorem continuous_dep_periodic {nu T G : ℝ} (hnu : 0 ≤ nu) (hT : 0 < T)
    {u₀ w₀ : Space n → Space n} {f v w : Space n → ℝ → Space n} {p q : Space n → ℝ → ℝ}
    (hv : NavierStokesExistenceAndSmoothnessPeriodic nu u₀ f v p)
    (hw : NavierStokesExistenceAndSmoothnessPeriodic nu w₀ f w q)
    (hG : ∀ t ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (w · t) x‖ ≤ G) :
    ∀ t ∈ Icc 0 T,
      ∫ x in {x : Space n | ∀ i, x i ∈ Set.Ico (0 : ℝ) 1}, ‖v x t - w x t‖ ^ 2 ≤
        Real.exp (2 * G * t) *
          ∫ x in {x : Space n | ∀ i, x i ∈ Set.Ico (0 : ℝ) 1}, ‖u₀ x - w₀ x‖ ^ 2 := by
  have hv' : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Icc 0 T) :=
    hv.velocity_smooth.mono (prod_mono_right Icc_subset_Ici_self)
  have hw' : ContDiffOn ℝ ∞ (↿w) (univ ×ˢ Icc 0 T) :=
    hw.velocity_smooth.mono (prod_mono_right Icc_subset_Ici_self)
  have hp' : ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Icc 0 T) :=
    hv.pressure_smooth.mono (prod_mono_right Icc_subset_Ici_self)
  have hq' : ContDiffOn ℝ ∞ (↿q) (univ ×ˢ Icc 0 T) :=
    hw.pressure_smooth.mono (prod_mono_right Icc_subset_Ici_self)
  let d : Space n → ℝ → Space n := fun x s => v x s - w x s
  have hd : ContDiffOn ℝ ∞ (↿d) (univ ×ˢ Icc 0 T) := hv'.sub hw'
  let E : ℝ → ℝ := fun s => ∫ x in box n, ‖d x s‖ ^ 2
  let E' : ℝ → ℝ := fun s => ∫ x in box n, 2 * inner ℝ (derivWithin (d x ·) (Icc 0 T) s) (d x s)
  have hdE : ∀ s ∈ Icc 0 T, HasDerivWithinAt E (E' s) (Icc 0 T) s :=
    fun s hs => hasDerivWithinAt_energy_Icc_n hT hd hs
  have hdt_match : ∀ (u : Space n → ℝ → Space n), ContDiffOn ℝ ∞ (↿u) (univ ×ˢ Ici 0) →
      ∀ s ∈ Icc 0 T, ∀ x, derivWithin (u x ·) (Icc 0 T) s = derivWithin (u x ·) (Ici 0) s := by
    intro u hu s hs x
    have h1 := (hasDerivWithinAt_time hu x hs.1).differentiableWithinAt.hasDerivWithinAt
    exact (h1.mono Icc_subset_Ici_self).derivWithin (uniqueDiffOn_Icc hT s hs)
  have hle : ∀ s ∈ Icc 0 T, E' s ≤ 2 * G * E s := fun s hs =>
    energy_deriv_le_of_diff hnu hT hv' hw' hp' hq' hs
      (hv.isOnePeriodic_velocity s hs.1) (hw.isOnePeriodic_velocity s hs.1)
      (hv.isOnePeriodic_pressure s hs.1) (hw.isOnePeriodic_pressure s hs.1)
      (fun x => hv.div_free x s hs.1) (fun x => hw.div_free x s hs.1)
      (fun x => by rw [hdt_match v hv.velocity_smooth s hs x]; exact hv.navier_stokes x s hs.1)
      (fun x => by rw [hdt_match w hw.velocity_smooth s hs x]; exact hw.navier_stokes x s hs.1)
      (hG s hs)
  have h0 : E 0 = ∫ x in box n, ‖u₀ x - w₀ x‖ ^ 2 := by
    simp [E, d, hv.initial_condition, hw.initial_condition]
  intro t ht
  have h := gronwall_exp_le hdE hle t ht
  rw [h0] at h
  exact h

/-- **Row D (automatic factor `C = exp (2 * G * T)`):** for any global smooth periodic reference
flow `w` and any horizon `T > 0`, there is a single constant `G ≥ 0` bounding `‖∇w‖` on `[0, T]`
so that every other solution with the same `ν ≥ 0` and force `f` stays within `exp (2 * G * T)`
times its initial squared `L²` distance. -/
theorem continuous_dep_exists_bound {nu T : ℝ} (hnu : 0 ≤ nu) (hT : 0 < T)
    {w₀ : Space n → Space n} {f w : Space n → ℝ → Space n} {q : Space n → ℝ → ℝ}
    (hw : NavierStokesExistenceAndSmoothnessPeriodic nu w₀ f w q) :
    ∃ G ≥ 0, ∀ (u₀ : Space n → Space n) (v : Space n → ℝ → Space n) (p : Space n → ℝ → ℝ),
      NavierStokesExistenceAndSmoothnessPeriodic nu u₀ f v p →
      ∀ t ∈ Icc 0 T,
        ∫ x in {x : Space n | ∀ i, x i ∈ Set.Ico (0 : ℝ) 1}, ‖v x t - w x t‖ ^ 2 ≤
          Real.exp (2 * G * T) *
            ∫ x in {x : Space n | ∀ i, x i ∈ Set.Ico (0 : ℝ) 1}, ‖u₀ x - w₀ x‖ ^ 2 := by
  obtain ⟨G, hG0, hG⟩ := exists_fderiv_bound hw.velocity_smooth hw.isOnePeriodic_velocity T
  refine ⟨G, hG0, fun u₀ v p hv t ht => ?_⟩
  refine (continuous_dep_periodic hnu hT hv hw hG t ht).trans ?_
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.2 (by nlinarith [ht.2]))
    (integral_nonneg fun _ => sq_nonneg _)

end LeanBoard.Stability
