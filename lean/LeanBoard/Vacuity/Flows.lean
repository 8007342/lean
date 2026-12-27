import LeanBoard.NS2D.GlobalTest
import LeanBoard.Proofs.Enstrophy
import LeanBoard.Proofs.NavierStokesScaling
import LeanBoard.Proofs.PeriodicUniqueness

/-!
# The conditions of the statements on flows can be met by flows that move

Two exact solutions in the plane, written down and checked here without any existence theorem: a shear flow that dies
out, `e^(-4π²νt) (sin 2πy, 0)`, which is periodic, and a vortex that spreads, which has finite energy.
The statements on flows in three dimensions have their tests in `NS3D/ContinuationTest.lean` and
`NS3D/SlowFlowTest.lean`. The table is in `research/lean/vacuity.md`.
-/

open MeasureTheory Set ContDiff
open scoped Laplacian

namespace LeanBoard.Vacuity

open NavierStokes (Space IsSolution)
open LeanBoard.NS2D.GlobalTest (shear shear_hasFDerivAt shear_ok)

/-- The Laplacian in the plane as two second derivatives, from the first derivative as a formula. -/
theorem laplacian_plane {f : Space 2 → Space 2} {f' : Space 2 → Space 2 →L[ℝ] Space 2}
    (h : ∀ x, HasFDerivAt f (f' x) x) (hd : Differentiable ℝ f') (x : Space 2) {a b : Space 2}
    (ha : fderiv ℝ (fun y => f' y (EuclideanSpace.single 0 1)) x (EuclideanSpace.single 0 1) = a)
    (hb : fderiv ℝ (fun y => f' y (EuclideanSpace.single 1 1)) x (EuclideanSpace.single 1 1) = b) : Δ f x = a + b := by
  have e : fderiv ℝ f = f' := funext fun x => (h x).fderiv
  have key : ∀ w : Space 2, fderiv ℝ (fun y => f' y w) x w = fderiv ℝ f' x w w := fun w => by
    rw [((hd x).hasFDerivAt.clm_apply (hasFDerivAt_const w x)).fderiv]
    simp
  rw [← ha, ← hb, key, key,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin 2) ℝ)]
  simp [Fin.sum_univ_two, iteratedFDeriv_two_apply, e]

/-! ### The shear flow -/

theorem coord_hasFDerivAt (i : Fin 2) (x : Space 2) :
    HasFDerivAt (fun x : Space 2 => x i) (EuclideanSpace.proj i : Space 2 →L[ℝ] ℝ) x :=
  (EuclideanSpace.proj i : Space 2 →L[ℝ] ℝ).hasFDerivAt

theorem shear_smooth : ContDiff ℝ ∞ shear := shear_ok.smooth

theorem shear_laplacian (x : Space 2) : Δ shear x = (-(4 * Real.pi ^ 2)) • shear x := by
  refine (laplacian_plane shear_hasFDerivAt (by fun_prop) x (a := 0) (b := (-(4 * Real.pi ^ 2)) • shear x)
    (by simp) ?_).trans (zero_add _)
  have h := (((((coord_hasFDerivAt 1 x).const_mul (2 * Real.pi)).cos).mul_const (2 * Real.pi)).smul_const
    (EuclideanSpace.single 0 1 : Space 2))
  have e : (fun y : Space 2 => ((Real.cos (2 * Real.pi * y 1) * (2 * Real.pi)) •
      (EuclideanSpace.proj 1 : Space 2 →L[ℝ] ℝ)).smulRight (EuclideanSpace.single 0 1 : Space 2)
        (EuclideanSpace.single 1 1)) = fun y : Space 2 =>
      (Real.cos (2 * Real.pi * y 1) * (2 * Real.pi)) • (EuclideanSpace.single 0 1 : Space 2) := by
    funext y; simp
  rw [e, h.fderiv]
  ext i
  fin_cases i <;> simp [shear]; ring

/-- The factor by which friction has slowed the flow at time `t`. -/
noncomputable def fade (nu t : ℝ) : ℝ := Real.exp (-(4 * Real.pi ^ 2 * nu) * t)

theorem fade_pos (nu t : ℝ) : 0 < fade nu t := Real.exp_pos _

theorem fade_hasDerivAt (nu t : ℝ) : HasDerivAt (fade nu) (-(4 * Real.pi ^ 2 * nu) * fade nu t) t := by
  have h : HasDerivAt (fun t : ℝ => -(4 * Real.pi ^ 2 * nu) * t) (-(4 * Real.pi ^ 2 * nu)) t := by
    simpa using (hasDerivAt_id t).const_mul (-(4 * Real.pi ^ 2 * nu))
  exact h.exp.congr_deriv (by simp only [fade]; ring)

theorem fading_fderiv (nu t : ℝ) (x : Space 2) :
    fderiv ℝ (fun x => fade nu t • shear x) x = fade nu t • fderiv ℝ shear x :=
  fderiv_fun_const_smul (shear_hasFDerivAt x).differentiableAt _

/-- The flow does not carry its own speed along: the term `(v · ∇)v` is 0. -/
theorem fading_transport (nu t : ℝ) (x : Space 2) :
    fderiv ℝ (fun x => fade nu t • shear x) x (fade nu t • shear x) = 0 := by
  rw [fading_fderiv, (shear_hasFDerivAt x).fderiv]
  simp [shear]

theorem fading_laplacian (nu t : ℝ) (x : Space 2) :
    Δ (fun x => fade nu t • shear x) x = (-(4 * Real.pi ^ 2) * fade nu t) • shear x := by
  have h := InnerProductSpace.laplacian_smul (𝕜 := ℝ) (fade nu t) (f := shear) (x := x)
    (shear_smooth.of_le (by simp)).contDiffAt
  rw [shear_laplacian, smul_smul] at h
  refine Eq.trans h ?_
  congr 1
  ring

theorem fading_time (nu t : ℝ) (x : Space 2) :
    HasDerivAt (fun s => fade nu s • shear x) ((-(4 * Real.pi ^ 2 * nu) * fade nu t) • shear x) t :=
  (fade_hasDerivAt nu t).smul_const _

theorem fade_smooth (nu : ℝ) : ContDiff ℝ ∞ (fade nu) := by unfold fade; fun_prop

/-- The fading shear flow solves the equations in Clay's periodic sense, with any constant `c` as the pressure. -/
theorem fading_periodic (nu c : ℝ) : ClayNavierStokes.NavierStokesExistenceAndSmoothnessPeriodic nu shear 0
    (fun x t => fade nu t • shear x) (fun _ _ => c) where
  navier_stokes x t ht := by
    rw [(fading_time nu t x).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht), fading_transport, fading_laplacian]
    simp only [gradient, fderiv_fun_const, Pi.zero_apply, map_zero, sub_zero, add_zero, smul_smul]
    congr 1
    ring
  div_free x t _ := by
    have h := shear_ok.div_free x
    unfold ClayNavierStokes.divergence at h ⊢
    rw [fading_fderiv]
    simp [h]
  initial_condition x := by simp [fade]
  velocity_smooth := (((fade_smooth nu).comp contDiff_snd).smul (shear_smooth.comp contDiff_fst)).contDiffOn
  pressure_smooth := contDiffOn_const
  isOnePeriodic_velocity t _ x i := by simp only [shear_ok.isOnePeriodic x i]
  isOnePeriodic_pressure _ _ _ _ := rfl

/-- The fluid spins at the origin at all times, so the integrals in the statement on the enstrophy are not all of 0. -/
theorem fading_vorticity (nu t : ℝ) : ClayNavierStokes.vorticity (fun x => fade nu t • shear x) 0 ≠ 0 := by
  unfold ClayNavierStokes.vorticity
  rw [fading_fderiv, (shear_hasFDerivAt 0).fderiv]
  simp [(fade_pos nu t).ne', Real.pi_ne_zero]

example {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ∫ x in {x : Space 2 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, ClayNavierStokes.vorticity (fun x => fade 1 t • shear x) x ^ 2 ≤
      ∫ x in {x : Space 2 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, ClayNavierStokes.vorticity (fun x => fade 1 s • shear x) x ^ 2 :=
  ClayNavierStokes.enstrophy_antitone zero_le_one (fading_periodic 1 0) hs hst

/-- Uniqueness, with two solutions that are not the same: their pressures differ. The velocities must agree, by the
theorem itself, so no example can have two different ones. -/
example : (fun (_ : Space 2) (_ : ℝ) => (0 : ℝ)) ≠ (fun _ _ => 1) ∧
    ∀ t ≥ 0, ∀ x, fade 1 t • shear x = fade 1 t • shear x :=
  ⟨fun h => zero_ne_one (congrFun (congrFun h 0) 0),
    ClayNavierStokes.periodic_uniqueness zero_le_one (fading_periodic 1 0) (fading_periodic 1 1)⟩

/-! ### A vortex with finite energy -/

/-- The factor of the turning speed at time `t`. -/
noncomputable def spin (t : ℝ) (x : Space 2) : ℝ := ((1 + t) ^ 2)⁻¹ * Real.exp (-(x 0 ^ 2 + x 1 ^ 2) / (4 * (1 + t)))

/-- The point turned by a quarter of a circle. -/
noncomputable def turn (x : Space 2) : Space 2 := (-x 1) • EuclideanSpace.single 0 1 + x 0 • EuclideanSpace.single 1 1

/-- A vortex that spreads: the point `x` moves at right angles to `x`. -/
noncomputable def vortex (t : ℝ) (x : Space 2) : Space 2 := spin t x • turn x

/-- The pressure that holds it together. -/
noncomputable def vortexP (t : ℝ) (x : Space 2) : ℝ :=
  -(((1 + t) ^ 3)⁻¹ * Real.exp (-(x 0 ^ 2 + x 1 ^ 2) / (2 * (1 + t))))

/-- The linear map `turn`. -/
noncomputable def turnL : Space 2 →L[ℝ] Space 2 :=
  (-(EuclideanSpace.proj 1 : Space 2 →L[ℝ] ℝ)).smulRight (EuclideanSpace.single 0 1) +
    (EuclideanSpace.proj 0 : Space 2 →L[ℝ] ℝ).smulRight (EuclideanSpace.single 1 1)

theorem turn_eq (x : Space 2) : turn x = turnL x := by simp [turn, turnL]

/-- `v ↦ x · v`. -/
noncomputable def dotL (x : Space 2) : Space 2 →L[ℝ] ℝ :=
  x 0 • (EuclideanSpace.proj 0 : Space 2 →L[ℝ] ℝ) + x 1 • (EuclideanSpace.proj 1 : Space 2 →L[ℝ] ℝ)

theorem gauss_hasFDerivAt (c : ℝ) (x : Space 2) : HasFDerivAt (fun x : Space 2 => Real.exp (-(x 0 ^ 2 + x 1 ^ 2) / c))
    ((Real.exp (-(x 0 ^ 2 + x 1 ^ 2) / c) * (-2 / c)) • dotL x) x := by
  have h := ((((coord_hasFDerivAt 0 x).pow 2).add ((coord_hasFDerivAt 1 x).pow 2)).neg.mul_const c⁻¹).exp
  simp only [← div_eq_mul_inv] at h
  refine h.congr_fderiv ?_
  ext v
  simp [dotL]
  ring

theorem spin_hasFDerivAt (t : ℝ) (x : Space 2) :
    HasFDerivAt (spin t) ((spin t x * (-2 / (4 * (1 + t)))) • dotL x) x := by
  refine ((gauss_hasFDerivAt (4 * (1 + t)) x).const_mul ((1 + t) ^ 2)⁻¹).congr_fderiv ?_
  rw [smul_smul]; congr 1; simp only [spin]; ring

theorem vortex_hasFDerivAt (t : ℝ) (x : Space 2) : HasFDerivAt (vortex t)
    (spin t x • turnL + ((spin t x * (-2 / (4 * (1 + t)))) • dotL x).smulRight (turn x)) x := by
  have h : HasFDerivAt turn turnL x := by
    rw [show turn = turnL from funext turn_eq]; exact turnL.hasFDerivAt
  exact (spin_hasFDerivAt t x).smul h

theorem dotL_diff : Differentiable ℝ dotL := by unfold dotL; fun_prop

theorem spin_diff (t : ℝ) : Differentiable ℝ (spin t) := fun x => (spin_hasFDerivAt t x).differentiableAt

theorem vortex_laplacian {t : ℝ} (ht : 0 ≤ t) (x : Space 2) : Δ (vortex t) x =
    (spin t x * ((x 0 ^ 2 + x 1 ^ 2) / (4 * (1 + t) ^ 2) - 2 / (1 + t))) • turn x := by
  have h1 : 1 + t ≠ 0 := by positivity
  have hs := spin_hasFDerivAt t x
  have h0 := coord_hasFDerivAt 0 x
  have h2 := coord_hasFDerivAt 1 x
  set k := -2 / (4 * (1 + t)) with hk
  have hdiff : Differentiable ℝ fun x : Space 2 =>
      spin t x • turnL + ((spin t x * k) • dotL x).smulRight (turn x) := by
    have := spin_diff t
    have := dotL_diff
    have ht : Differentiable ℝ turn := by unfold turn; fun_prop
    fun_prop
  have e0 : (fun y : Space 2 => (spin t y • turnL + ((spin t y * k) • dotL y).smulRight (turn y))
      (EuclideanSpace.single 0 1)) = fun y => (-(spin t y * k * y 0 * y 1)) • EuclideanSpace.single 0 1 +
        (spin t y + spin t y * k * y 0 * y 0) • EuclideanSpace.single 1 1 := by
    funext y; ext i; fin_cases i <;> simp [turnL, dotL, turn]
  have e1 : (fun y : Space 2 => (spin t y • turnL + ((spin t y * k) • dotL y).smulRight (turn y))
      (EuclideanSpace.single 1 1)) = fun y => (-(spin t y + spin t y * k * y 1 * y 1)) • EuclideanSpace.single 0 1 +
        (spin t y * k * y 1 * y 0) • EuclideanSpace.single 1 1 := by
    funext y; ext i; fin_cases i <;> simp [turnL, dotL, turn]; ring
  have d0 := ((((hs.mul_const k).mul h0).mul h2).neg.smul_const (EuclideanSpace.single 0 1 : Space 2)).add
    ((hs.add (((hs.mul_const k).mul h0).mul h0)).smul_const (EuclideanSpace.single 1 1 : Space 2))
  have d1 := ((hs.add (((hs.mul_const k).mul h2).mul h2)).neg.smul_const (EuclideanSpace.single 0 1 : Space 2)).add
    ((((hs.mul_const k).mul h2).mul h0).smul_const (EuclideanSpace.single 1 1 : Space 2))
  refine (laplacian_plane (vortex_hasFDerivAt t) hdiff x
    (a := (-(spin t x * k * (k * x 0 * x 0 * x 1 + x 1))) • EuclideanSpace.single 0 1 +
      (spin t x * k * (3 * x 0 + k * x 0 * x 0 * x 0)) • EuclideanSpace.single 1 1)
    (b := (-(spin t x * k * (3 * x 1 + k * x 1 * x 1 * x 1))) • EuclideanSpace.single 0 1 +
      (spin t x * k * (k * x 1 * x 1 * x 0 + x 0)) • EuclideanSpace.single 1 1)
    ?_ ?_).trans ?_
  · rw [e0]
    refine (congrArg (fun L : Space 2 →L[ℝ] Space 2 => L (EuclideanSpace.single 0 1)) d0.fderiv).trans ?_
    ext i; fin_cases i <;> simp [dotL] <;> ring
  · rw [e1]
    refine (congrArg (fun L : Space 2 →L[ℝ] Space 2 => L (EuclideanSpace.single 1 1)) d1.fderiv).trans ?_
    ext i; fin_cases i <;> simp [dotL] <;> ring
  · ext i; fin_cases i <;> simp [turn, hk] <;> field_simp <;> ring

theorem vortex_time {t : ℝ} (ht : 0 ≤ t) (x : Space 2) : HasDerivAt (fun s => vortex s x)
    ((spin t x * ((x 0 ^ 2 + x 1 ^ 2) / (4 * (1 + t) ^ 2) - 2 / (1 + t))) • turn x) t := by
  have h1 : 1 + t ≠ 0 := by positivity
  have hl : HasDerivAt (fun s : ℝ => 1 + s) 1 t := (hasDerivAt_id t).const_add 1
  have ha := (hl.pow 2).inv (pow_ne_zero 2 h1)
  have hb := ((hasDerivAt_const t (-(x 0 ^ 2 + x 1 ^ 2))).div (hl.const_mul 4) (by positivity)).exp
  refine ((ha.mul hb).smul_const (turn x)).congr_deriv ?_
  congr 1
  simp [spin]
  field_simp
  ring

theorem vortexP_gradient {t : ℝ} (ht : 0 ≤ t) (x : Space 2) : gradient (vortexP t) x = (spin t x) ^ 2 • x := by
  have h1 : 1 + t ≠ 0 := by positivity
  have h := ((gauss_hasFDerivAt (2 * (1 + t)) x).const_mul ((1 + t) ^ 3)⁻¹).neg
  have hE : Real.exp (-(x 0 ^ 2 + x 1 ^ 2) / (2 * (1 + t))) = Real.exp (-(x 0 ^ 2 + x 1 ^ 2) / (4 * (1 + t))) ^ 2 := by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; field_simp; ring
  refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.2 (h.congr_fderiv ?_))
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, inner_smul_left, PiLp.inner_apply, Fin.sum_univ_two, dotL, spin, hE]
  simp
  field_simp
  ring

/-- The vortex solves the equations with viscosity 1. -/
theorem vortex_solution : IsSolution 1 vortex vortexP where
  smooth_u := by
    have hs : ContDiffOn ℝ ∞ (fun z : ℝ × Space 2 => spin z.1 z.2) (Ici 0 ×ˢ univ) := by
      unfold spin
      have h : ∀ z ∈ (Ici (0 : ℝ) ×ˢ (univ : Set (Space 2))), (1 + z.1) ≠ 0 := fun z hz => by
        have : 0 ≤ z.1 := hz.1
        positivity
      have h2 : ContDiffOn ℝ ∞ (fun z : ℝ × Space 2 => (1 + z.1) ^ 2) (Ici 0 ×ˢ univ) := by fun_prop
      refine (h2.inv fun z hz => pow_ne_zero 2 (h z hz)).mul ?_
      exact (ContDiffOn.div (by fun_prop) (by fun_prop) fun z hz => mul_ne_zero (by norm_num) (h z hz)).exp
    have ht : ContDiff ℝ ∞ (fun z : ℝ × Space 2 => turn z.2) := by unfold turn; fun_prop
    exact hs.smul ht.contDiffOn
  smooth_p := by
    unfold vortexP
    have h : ∀ z ∈ (Ici (0 : ℝ) ×ˢ (univ : Set (Space 2))), (1 + z.1) ≠ 0 := fun z hz => by
      have : 0 ≤ z.1 := hz.1
      positivity
    have h2 : ContDiffOn ℝ ∞ (fun z : ℝ × Space 2 => (1 + z.1) ^ 3) (Ici 0 ×ˢ univ) := by fun_prop
    refine ((h2.inv fun z hz => pow_ne_zero 3 (h z hz)).mul ?_).neg
    exact (ContDiffOn.div (by fun_prop) (by fun_prop) fun z hz => mul_ne_zero (by norm_num) (h z hz)).exp
  momentum t ht x := by
    rw [(vortex_time ht.le x).deriv, vortex_laplacian ht.le, vortexP_gradient ht.le, (vortex_hasFDerivAt t x).fderiv,
      one_smul, sub_eq_add_neg]
    ext i
    fin_cases i <;> simp [vortex, turnL, dotL, turn] <;> ring
  incompressible t _ x := by
    simp [NavierStokes.divergence, (vortex_hasFDerivAt t x).fderiv, Fin.sum_univ_two, turnL, dotL, turn]
    ring

theorem vortex_norm_sq (t : ℝ) (x : Space 2) : ‖vortex t x‖ ^ 2 = spin t x ^ 2 * ‖x‖ ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, vortex, turn, mul_pow]
  ring

/-- Its energy is finite and not 0, at every time. -/
theorem vortex_energy {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun x => ‖vortex t x‖ ^ 2) ∧ 0 < ∫ x, ‖vortex t x‖ ^ 2 := by
  have h1 : 0 < 1 + t := by positivity
  have hc : Continuous fun x => ‖vortex t x‖ ^ 2 :=
    (continuous_iff_continuousAt.2 fun x => (vortex_hasFDerivAt t x).continuousAt).norm.pow 2
  have hi : Integrable (fun x => ‖vortex t x‖ ^ 2) := by
    have hg : Integrable fun x : Space 2 => Real.exp (-(1 / (4 * (1 + t))) * ‖x‖ ^ 2) := by
      have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Space 2) (b := ((1 / (4 * (1 + t)) : ℝ) : ℂ))
        (by rw [Complex.ofReal_re]; positivity) 0 0).norm
      refine h.congr (Filter.Eventually.of_forall fun x => ?_)
      simp only [Complex.norm_exp]
      norm_num [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_neg]
    refine (hg.const_mul (((1 + t) ^ 2)⁻¹ ^ 2 * (4 * (1 + t)))).mono' hc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity), vortex_norm_sq]
    have e : x 0 ^ 2 + x 1 ^ 2 = ‖x‖ ^ 2 := by simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    set r := ‖x‖ ^ 2 / (4 * (1 + t)) with hr
    have hr' : ‖x‖ ^ 2 = 4 * (1 + t) * r := by rw [hr]; field_simp
    have e1 : spin t x = ((1 + t) ^ 2)⁻¹ * Real.exp (-r) := by rw [spin, e, neg_div]
    have e2 : -(1 / (4 * (1 + t))) * ‖x‖ ^ 2 = -r := by rw [hr]; ring
    have h2 : r * Real.exp (-r) ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos r)]
      linarith [Real.add_one_le_exp r]
    rw [e1, e2, hr']
    calc _ = ((1 + t) ^ 2)⁻¹ ^ 2 * (4 * (1 + t)) * Real.exp (-r) * (r * Real.exp (-r)) := by ring
      _ ≤ ((1 + t) ^ 2)⁻¹ ^ 2 * (4 * (1 + t)) * Real.exp (-r) * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  refine ⟨hi, ?_⟩
  rw [integral_pos_iff_support_of_nonneg (fun x => by positivity) hi]
  refine hc.isOpen_support.measure_pos volume ⟨EuclideanSpace.single 0 1, ?_⟩
  rw [Function.mem_support, vortex_norm_sq]
  have : spin t (EuclideanSpace.single 0 1) ≠ 0 := by unfold spin; positivity
  simp [this]

/-- The scaling law applied to the vortex, with the factor 2: an equation between two energies that are
finite and not 0. -/
example : IsSolution 1 (fun t x => (2 : ℝ) • vortex (2 ^ 2 * t) ((2 : ℝ) • x))
      (fun t x => 2 ^ 2 * vortexP (2 ^ 2 * t) ((2 : ℝ) • x)) ∧
    0 < ∫ x, ‖(2 : ℝ) • vortex (2 ^ 2 * 1) ((2 : ℝ) • x)‖ ^ 2 := by
  obtain ⟨h1, h2⟩ := NavierStokes.scaling two_pos vortex_solution
  refine ⟨h1, ?_⟩
  rw [h2 1 zero_le_one]
  exact mul_pos (by positivity) (vortex_energy (by norm_num)).2

end LeanBoard.Vacuity
