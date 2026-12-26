import Mathlib
import LeanBoard.NS3D.Defs
import LeanBoard.NS3D.SobolevTorus

/-!
# M8: Fourier–Smooth Periodic Bridge on the 3-Torus `𝕋³ = (ℝ/ℤ)³`

Proves `initial_data_to_modes3` (M8 of `plan/ns-next.md` / `LeanBoard/Drafts/NSNext.lean`):
every smooth 1-periodic divergence-free initial velocity field `u₀ : Space 3 → Space 3`
yields rapidly decaying, real, divergence-free Fourier modes `m₀ : Mode3` whose Fourier
series `evalMode3 m₀` reproduces `u₀` pointwise everywhere.
-/

open MeasureTheory Set Filter Topology Complex
open scoped BigOperators ContDiff Laplacian

namespace LeanBoard.NS3D

namespace FourierBridge3

/-- Point in `Space 3` from a nested triple `ℝ × (ℝ × ℝ)` of real coordinates. -/
noncomputable def pt3 (z : ℝ × (ℝ × ℝ)) : ClayNavierStokes.Space 3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![z.1, z.2.1, z.2.2]

@[simp] lemma pt3_apply_zero (z : ℝ × (ℝ × ℝ)) : pt3 z 0 = z.1 := by simp [pt3]
@[simp] lemma pt3_apply_one (z : ℝ × (ℝ × ℝ)) : pt3 z 1 = z.2.1 := by simp [pt3]
@[simp] lemma pt3_apply_two (z : ℝ × (ℝ × ℝ)) : pt3 z 2 = z.2.2 := by simp [pt3]

lemma pt3_eq_add_smul (z : ℝ × (ℝ × ℝ)) :
    pt3 z = z.1 • EuclideanSpace.single 0 1 + z.2.1 • EuclideanSpace.single 1 1 +
      z.2.2 • EuclideanSpace.single 2 1 := by
  ext i; fin_cases i <;> simp [pt3]

lemma continuous_pt3 : Continuous pt3 := by
  rw [show pt3 = fun z : ℝ × (ℝ × ℝ) =>
      z.1 • EuclideanSpace.single 0 1 + z.2.1 • EuclideanSpace.single 1 1 +
      z.2.2 • EuclideanSpace.single 2 1 from funext pt3_eq_add_smul]
  fun_prop

lemma pt3_add_0 (x y w h : ℝ) : pt3 (x + h, y, w) = pt3 (x, y, w) + h • EuclideanSpace.single 0 1 := by
  ext i; fin_cases i <;> simp [pt3]

lemma pt3_add_1 (x y w h : ℝ) : pt3 (x, y + h, w) = pt3 (x, y, w) + h • EuclideanSpace.single 1 1 := by
  ext i; fin_cases i <;> simp [pt3]

lemma pt3_add_2 (x y w h : ℝ) : pt3 (x, y, w + h) = pt3 (x, y, w) + h • EuclideanSpace.single 2 1 := by
  ext i; fin_cases i <;> simp [pt3]

/-- Lebesgue measure restricted to `(0, 1]`. -/
noncomputable abbrev unitMeasIoc : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)

/-- Product measure on `(0, 1]³` modeled on `ℝ × (ℝ × ℝ)`. -/
noncomputable abbrev unitMeas3 : Measure (ℝ × (ℝ × ℝ)) :=
  unitMeasIoc.prod (unitMeasIoc.prod unitMeasIoc)

lemma unitMeasIoc_univ : unitMeasIoc Set.univ = 1 := by
  simp [unitMeasIoc]

/-- Complex-valued 3D Fourier coefficient over `(0, 1]³`. -/
noncomputable def fourierCoeff3D (g : ClayNavierStokes.Space 3 → ℂ) (k : Freq3) : ℂ :=
  ∫ z, Complex.exp (-2 * Real.pi * Complex.I *
    ((k 0 : ℂ) * (z.1 : ℂ) + (k 1 : ℂ) * (z.2.1 : ℂ) + (k 2 : ℂ) * (z.2.2 : ℂ))) *
    g (pt3 z) ∂unitMeas3

/-- Coordinate partial derivative `∂_j g` of a function `Space 3 → ℂ`. -/
noncomputable def partialDeriv3 (j : Fin 3) (g : ClayNavierStokes.Space 3 → ℂ)
    (x : ClayNavierStokes.Space 3) : ℂ :=
  fderiv ℝ g x (EuclideanSpace.single j 1)

/-! ## Periodicity and differentiation helpers -/

lemma isOnePeriodic_add_zsmul {α : Sort*} {g : ClayNavierStokes.Space 3 → α}
    (hg : ClayNavierStokes.IsOnePeriodic g) (x : ClayNavierStokes.Space 3) (i : Fin 3) (m : ℤ) :
    g (x + (m : ℝ) • EuclideanSpace.single i 1) = g x := by
  induction m using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have h1 : x + (((n : ℤ) + 1 : ℤ) : ℝ) • EuclideanSpace.single i 1 =
        (x + ((n : ℤ) : ℝ) • EuclideanSpace.single i 1) + EuclideanSpace.single i 1 := by
      rw [Int.cast_add, Int.cast_one, add_smul, one_smul, add_assoc]
    rw [h1, hg, ih]
  | pred n ih =>
    have h1 : (x + ((-(n : ℤ) - 1 : ℤ) : ℝ) • EuclideanSpace.single i 1) + EuclideanSpace.single i 1 =
        x + ((-(n : ℤ) : ℤ) : ℝ) • EuclideanSpace.single i 1 := by
      rw [Int.cast_sub, Int.cast_one, sub_smul, one_smul]; abel
    rw [← hg, h1, ih]

lemma isOnePeriodic_add_freq3 {α : Sort*} {g : ClayNavierStokes.Space 3 → α}
    (hg : ClayNavierStokes.IsOnePeriodic g) (x : ClayNavierStokes.Space 3) (m : Freq3) :
    g (x + (m 0 : ℝ) • EuclideanSpace.single 0 1 + (m 1 : ℝ) • EuclideanSpace.single 1 1 +
      (m 2 : ℝ) • EuclideanSpace.single 2 1) = g x := by
  rw [isOnePeriodic_add_zsmul hg, isOnePeriodic_add_zsmul hg, isOnePeriodic_add_zsmul hg]

lemma partialDeriv3_contDiff {j : Fin 3} {g : ClayNavierStokes.Space 3 → ℂ}
    (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (partialDeriv3 j g) := by
  unfold partialDeriv3
  exact (hg.fderiv_right (by simp)).clm_apply contDiff_const

lemma partialDeriv3_isOnePeriodic {j : Fin 3} {g : ClayNavierStokes.Space 3 → ℂ}
    (hg : ClayNavierStokes.IsOnePeriodic g) : ClayNavierStokes.IsOnePeriodic (partialDeriv3 j g) := by
  intro x i
  unfold partialDeriv3
  have heq : (fun y => g (y + EuclideanSpace.single i 1)) = g := funext fun y => hg y i
  have hfd : fderiv ℝ g (x + EuclideanSpace.single i 1) = fderiv ℝ g x := by
    rw [← fderiv_comp_add_right, heq]
  rw [hfd]

lemma iterated_partialDeriv3_contDiff {j : Fin 3} {g : ClayNavierStokes.Space 3 → ℂ}
    (hg : ContDiff ℝ ∞ g) (p : ℕ) : ContDiff ℝ ∞ ((partialDeriv3 j)^[p] g) := by
  induction p with
  | zero => simpa using hg
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact partialDeriv3_contDiff ih

lemma iterated_partialDeriv3_isOnePeriodic {j : Fin 3} {g : ClayNavierStokes.Space 3 → ℂ}
    (hg : ClayNavierStokes.IsOnePeriodic g) (p : ℕ) :
    ClayNavierStokes.IsOnePeriodic ((partialDeriv3 j)^[p] g) := by
  induction p with
  | zero => simpa using hg
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact partialDeriv3_isOnePeriodic ih

lemma hasDerivAt_pt3_0 {g : ClayNavierStokes.Space 3 → ℂ} (hg : ContDiff ℝ ∞ g) (x y w : ℝ) :
    HasDerivAt (fun s => g (pt3 (s, y, w))) (partialDeriv3 0 g (pt3 (x, y, w))) x := by
  have h1 : HasFDerivAt g (fderiv ℝ g (pt3 (x, y, w))) (pt3 (x, y, w)) :=
    (hg.differentiable (by simp) _).hasFDerivAt
  have h2 : HasDerivAt (fun s : ℝ => pt3 (s, y, w)) (EuclideanSpace.single 0 1) x := by
    have hlin : (fun s : ℝ => pt3 (s, y, w)) =
        fun s : ℝ => s • EuclideanSpace.single 0 1 +
          (y • EuclideanSpace.single 1 1 + w • EuclideanSpace.single 2 1) :=
      funext fun s => by rw [pt3_eq_add_smul, add_assoc]
    rw [hlin]
    simpa using ((hasDerivAt_id x).smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).add_const
      (y • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) + w • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
  exact h1.comp_hasDerivAt x h2

lemma hasDerivAt_pt3_1 {g : ClayNavierStokes.Space 3 → ℂ} (hg : ContDiff ℝ ∞ g) (x y w : ℝ) :
    HasDerivAt (fun s => g (pt3 (x, s, w))) (partialDeriv3 1 g (pt3 (x, y, w))) y := by
  have h1 : HasFDerivAt g (fderiv ℝ g (pt3 (x, y, w))) (pt3 (x, y, w)) :=
    (hg.differentiable (by simp) _).hasFDerivAt
  have h2 : HasDerivAt (fun s : ℝ => pt3 (x, s, w)) (EuclideanSpace.single 1 1) y := by
    have hlin : (fun s : ℝ => pt3 (x, s, w)) =
        fun s : ℝ => s • EuclideanSpace.single 1 1 +
          (x • EuclideanSpace.single 0 1 + w • EuclideanSpace.single 2 1) :=
      funext fun s => by rw [pt3_eq_add_smul]; abel
    rw [hlin]
    simpa using ((hasDerivAt_id y).smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))).add_const
      (x • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) + w • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
  exact h1.comp_hasDerivAt y h2

lemma hasDerivAt_pt3_2 {g : ClayNavierStokes.Space 3 → ℂ} (hg : ContDiff ℝ ∞ g) (x y w : ℝ) :
    HasDerivAt (fun s => g (pt3 (x, y, s))) (partialDeriv3 2 g (pt3 (x, y, w))) w := by
  have h1 : HasFDerivAt g (fderiv ℝ g (pt3 (x, y, w))) (pt3 (x, y, w)) :=
    (hg.differentiable (by simp) _).hasFDerivAt
  have h2 : HasDerivAt (fun s : ℝ => pt3 (x, y, s)) (EuclideanSpace.single 2 1) w := by
    have hlin : (fun s : ℝ => pt3 (x, y, s)) =
        fun s : ℝ => (x • EuclideanSpace.single 0 1 + y • EuclideanSpace.single 1 1) +
          s • EuclideanSpace.single 2 1 :=
      funext fun s => pt3_eq_add_smul (x, y, s)
    rw [hlin]
    simpa using ((hasDerivAt_id w).smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).const_add
      (x • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) + y • EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
  exact h1.comp_hasDerivAt w h2

/-! ## Integration by parts on `(0, 1]` and 3D Fourier-derivative identities -/

lemma exp_neg_two_pi_I_int (n : ℤ) :
    Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (1 : ℂ)) = 1 := by
  have h : -2 * Real.pi * Complex.I * (n : ℂ) * (1 : ℂ) = ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

lemma ibp_unit_interval {h h' : ℝ → ℂ} (hh : ∀ t, HasDerivAt h (h' t) t)
    (hh' : Continuous h') (hper : h 1 = h 0) (n : ℤ) :
    ∫ t in (0 : ℝ)..1, Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ)) * h' t =
      (2 * Real.pi * Complex.I * (n : ℂ)) *
        ∫ t in (0 : ℝ)..1, Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ)) * h t := by
  let a : ℂ := -2 * Real.pi * Complex.I * (n : ℂ)
  let u : ℝ → ℂ := fun t => Complex.exp (a * (t : ℂ))
  let u' : ℝ → ℂ := fun t => a * Complex.exp (a * (t : ℂ))
  have hu : ∀ t, HasDerivAt u (u' t) t := by
    intro t
    have hlin : HasDerivAt (fun s : ℝ => a * (s : ℂ)) a t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul a
    simpa [u, u', mul_comm] using hlin.cexp
  have hcont_u' : Continuous u' := by unfold u'; fun_prop
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := u) (u' := u') (v := h) (v' := h') (a := 0) (b := 1)
    (fun t _ => hu t) (fun t _ => hh t)
    (hcont_u'.intervalIntegrable 0 1) (hh'.intervalIntegrable 0 1)
  have hu1 : u 1 = 1 := by simpa [u, a] using exp_neg_two_pi_I_int n
  have hu0 : u 0 = 1 := by simp [u]
  have hbdry : u 1 * h 1 - u 0 * h 0 = 0 := by rw [hu1, hu0, hper]; ring
  rw [hbdry, zero_sub] at hibp
  have hpull : ∫ t in (0 : ℝ)..1, u' t * h t = a * ∫ t in (0 : ℝ)..1, u t * h t := by
    have heq : (fun t => u' t * h t) = fun t => a * (u t * h t) := by
      funext t; simp [u', u, mul_assoc]
    rw [heq, intervalIntegral.integral_const_mul]
  rw [hpull] at hibp
  calc ∫ t in (0 : ℝ)..1, Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ)) * h' t
      = ∫ t in (0 : ℝ)..1, u t * h' t := rfl
    _ = -(a * ∫ t in (0 : ℝ)..1, u t * h t) := hibp
    _ = (2 * Real.pi * Complex.I * (n : ℂ)) * ∫ t in (0 : ℝ)..1, u t * h t := by
        dsimp only [a]; ring

lemma integrable_square_Ioc {F : ℝ × ℝ → ℂ} (hF : Continuous F) :
    Integrable F (unitMeasIoc.prod unitMeasIoc) := by
  rw [Measure.prod_restrict]
  exact (hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

lemma integrable_cube_Ioc {F : ℝ × (ℝ × ℝ) → ℂ} (hF : Continuous F) :
    Integrable F unitMeas3 := by
  unfold unitMeas3
  rw [Measure.prod_restrict, Measure.prod_restrict]
  exact (hF.continuousOn.integrableOn_compact
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).mono_set
    (prod_mono Ioc_subset_Icc_self (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self))

lemma fourierCoeff3D_eq_iterated_0 {g : ClayNavierStokes.Space 3 → ℂ} (hg : Continuous g) (k : Freq3) :
    fourierCoeff3D g k =
      ∫ q, Complex.exp (-2 * Real.pi * Complex.I * ((k 1 : ℂ) * (q.1 : ℂ) + (k 2 : ℂ) * (q.2 : ℂ))) *
        (∫ x in (0 : ℝ)..1, Complex.exp (-2 * Real.pi * Complex.I * (k 0 : ℂ) * (x : ℂ)) *
          g (pt3 (x, q.1, q.2))) ∂(unitMeasIoc.prod unitMeasIoc) := by
  let F : ℝ × (ℝ × ℝ) → ℂ := fun z =>
    Complex.exp (-2 * Real.pi * Complex.I *
      ((k 0 : ℂ) * (z.1 : ℂ) + (k 1 : ℂ) * (z.2.1 : ℂ) + (k 2 : ℂ) * (z.2.2 : ℂ))) * g (pt3 z)
  have hF : Continuous F := by unfold F; have hpt := continuous_pt3; fun_prop
  have hint := integrable_cube_Ioc hF
  change ∫ z, F z ∂unitMeas3 = _
  rw [MeasureTheory.integral_prod F hint, MeasureTheory.integral_integral_swap hint]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun q => ?_)
  simp only [unitMeasIoc, ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ => ?_
  dsimp only [F]
  have hexp : -2 * (Real.pi : ℂ) * Complex.I *
      ((k 0 : ℂ) * (x : ℂ) + (k 1 : ℂ) * (q.1 : ℂ) + (k 2 : ℂ) * (q.2 : ℂ)) =
      (-2 * (Real.pi : ℂ) * Complex.I * ((k 1 : ℂ) * (q.1 : ℂ) + (k 2 : ℂ) * (q.2 : ℂ))) +
      (-2 * (Real.pi : ℂ) * Complex.I * (k 0 : ℂ) * (x : ℂ)) := by ring
  rw [hexp, Complex.exp_add]
  ring

lemma fourierCoeff3D_eq_iterated_1 {g : ClayNavierStokes.Space 3 → ℂ} (hg : Continuous g) (k : Freq3) :
    fourierCoeff3D g k =
      ∫ x in (0 : ℝ)..1, ∫ w in (0 : ℝ)..1,
        Complex.exp (-2 * Real.pi * Complex.I * ((k 0 : ℂ) * (x : ℂ) + (k 2 : ℂ) * (w : ℂ))) *
        (∫ y in (0 : ℝ)..1, Complex.exp (-2 * Real.pi * Complex.I * (k 1 : ℂ) * (y : ℂ)) *
          g (pt3 (x, y, w))) := by
  let F : ℝ × (ℝ × ℝ) → ℂ := fun z =>
    Complex.exp (-2 * Real.pi * Complex.I *
      ((k 0 : ℂ) * (z.1 : ℂ) + (k 1 : ℂ) * (z.2.1 : ℂ) + (k 2 : ℂ) * (z.2.2 : ℂ))) * g (pt3 z)
  have hF : Continuous F := by unfold F; have hpt := continuous_pt3; fun_prop
  have hint := integrable_cube_Ioc hF
  change ∫ z, F z ∂unitMeas3 = _
  rw [MeasureTheory.integral_prod F hint]
  simp only [unitMeasIoc, ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  refine intervalIntegral.integral_congr fun x _ => ?_
  have hFx : Continuous (fun q : ℝ × ℝ => F (x, q)) :=
    hF.comp (continuous_const.prodMk continuous_id)
  have hintx := integrable_square_Ioc hFx
  rw [MeasureTheory.integral_prod (fun q => F (x, q)) hintx,
    MeasureTheory.integral_integral_swap hintx]
  simp only [unitMeasIoc, ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  refine intervalIntegral.integral_congr fun w _ => ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun y _ => ?_
  dsimp only [F]
  have hexp : -2 * (Real.pi : ℂ) * Complex.I *
      ((k 0 : ℂ) * (x : ℂ) + (k 1 : ℂ) * (y : ℂ) + (k 2 : ℂ) * (w : ℂ)) =
      (-2 * (Real.pi : ℂ) * Complex.I * ((k 0 : ℂ) * (x : ℂ) + (k 2 : ℂ) * (w : ℂ))) +
      (-2 * (Real.pi : ℂ) * Complex.I * (k 1 : ℂ) * (y : ℂ)) := by ring
  rw [hexp, Complex.exp_add]
  ring

lemma fourierCoeff3D_eq_iterated_2 {g : ClayNavierStokes.Space 3 → ℂ} (hg : Continuous g) (k : Freq3) :
    fourierCoeff3D g k =
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
        Complex.exp (-2 * Real.pi * Complex.I * ((k 0 : ℂ) * (x : ℂ) + (k 1 : ℂ) * (y : ℂ))) *
        (∫ w in (0 : ℝ)..1, Complex.exp (-2 * Real.pi * Complex.I * (k 2 : ℂ) * (w : ℂ)) *
          g (pt3 (x, y, w))) := by
  let F : ℝ × (ℝ × ℝ) → ℂ := fun z =>
    Complex.exp (-2 * Real.pi * Complex.I *
      ((k 0 : ℂ) * (z.1 : ℂ) + (k 1 : ℂ) * (z.2.1 : ℂ) + (k 2 : ℂ) * (z.2.2 : ℂ))) * g (pt3 z)
  have hF : Continuous F := by unfold F; have hpt := continuous_pt3; fun_prop
  have hint := integrable_cube_Ioc hF
  change ∫ z, F z ∂unitMeas3 = _
  rw [MeasureTheory.integral_prod F hint]
  simp only [unitMeasIoc, ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  refine intervalIntegral.integral_congr fun x _ => ?_
  have hFx : Continuous (fun q : ℝ × ℝ => F (x, q)) :=
    hF.comp (continuous_const.prodMk continuous_id)
  have hintx := integrable_square_Ioc hFx
  rw [MeasureTheory.integral_prod (fun q => F (x, q)) hintx]
  simp only [unitMeasIoc, ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  refine intervalIntegral.integral_congr fun y _ => ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun w _ => ?_
  dsimp only [F]
  have hexp : -2 * (Real.pi : ℂ) * Complex.I *
      ((k 0 : ℂ) * (x : ℂ) + (k 1 : ℂ) * (y : ℂ) + (k 2 : ℂ) * (w : ℂ)) =
      (-2 * (Real.pi : ℂ) * Complex.I * ((k 0 : ℂ) * (x : ℂ) + (k 1 : ℂ) * (y : ℂ))) +
      (-2 * (Real.pi : ℂ) * Complex.I * (k 2 : ℂ) * (w : ℂ)) := by ring
  rw [hexp, Complex.exp_add]
  ring

lemma fourierCoeff3D_partialDeriv3_0 {g : ClayNavierStokes.Space 3 → ℂ}
    (hg : ContDiff ℝ ∞ g) (hper : ClayNavierStokes.IsOnePeriodic g) (k : Freq3) :
    fourierCoeff3D (partialDeriv3 0 g) k = (2 * Real.pi * Complex.I * (k 0 : ℂ)) * fourierCoeff3D g k := by
  have hg' : Continuous (partialDeriv3 0 g) := (partialDeriv3_contDiff hg).continuous
  rw [fourierCoeff3D_eq_iterated_0 hg' k, fourierCoeff3D_eq_iterated_0 hg.continuous k,
    ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun q => ?_)
  have hibp := ibp_unit_interval (h := fun x => g (pt3 (x, q.1, q.2)))
    (h' := fun x => partialDeriv3 0 g (pt3 (x, q.1, q.2)))
    (fun x => hasDerivAt_pt3_0 hg x q.1 q.2)
    (hg'.comp (continuous_pt3.comp (continuous_id.prodMk continuous_const)))
    (by
      have h1 : pt3 (1, q.1, q.2) = pt3 (0, q.1, q.2) + EuclideanSpace.single 0 1 := by
        simpa using pt3_add_0 0 q.1 q.2 1
      rw [h1, hper])
    (k 0)
  dsimp only
  rw [hibp]
  ring

lemma fourierCoeff3D_partialDeriv3_1 {g : ClayNavierStokes.Space 3 → ℂ}
    (hg : ContDiff ℝ ∞ g) (hper : ClayNavierStokes.IsOnePeriodic g) (k : Freq3) :
    fourierCoeff3D (partialDeriv3 1 g) k = (2 * Real.pi * Complex.I * (k 1 : ℂ)) * fourierCoeff3D g k := by
  have hg' : Continuous (partialDeriv3 1 g) := (partialDeriv3_contDiff hg).continuous
  rw [fourierCoeff3D_eq_iterated_1 hg' k, fourierCoeff3D_eq_iterated_1 hg.continuous k,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun w _ => ?_
  have hibp := ibp_unit_interval (h := fun y => g (pt3 (x, y, w)))
    (h' := fun y => partialDeriv3 1 g (pt3 (x, y, w)))
    (fun y => hasDerivAt_pt3_1 hg x y w)
    (hg'.comp (continuous_pt3.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))))
    (by
      have h1 : pt3 (x, 1, w) = pt3 (x, 0, w) + EuclideanSpace.single 1 1 := by
        simpa using pt3_add_1 x 0 w 1
      rw [h1, hper])
    (k 1)
  rw [hibp]
  ring

lemma fourierCoeff3D_partialDeriv3_2 {g : ClayNavierStokes.Space 3 → ℂ}
    (hg : ContDiff ℝ ∞ g) (hper : ClayNavierStokes.IsOnePeriodic g) (k : Freq3) :
    fourierCoeff3D (partialDeriv3 2 g) k = (2 * Real.pi * Complex.I * (k 2 : ℂ)) * fourierCoeff3D g k := by
  have hg' : Continuous (partialDeriv3 2 g) := (partialDeriv3_contDiff hg).continuous
  rw [fourierCoeff3D_eq_iterated_2 hg' k, fourierCoeff3D_eq_iterated_2 hg.continuous k,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun y _ => ?_
  have hibp := ibp_unit_interval (h := fun w => g (pt3 (x, y, w)))
    (h' := fun w => partialDeriv3 2 g (pt3 (x, y, w)))
    (fun w => hasDerivAt_pt3_2 hg x y w)
    (hg'.comp (continuous_pt3.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))))
    (by
      have h1 : pt3 (x, y, 1) = pt3 (x, y, 0) + EuclideanSpace.single 2 1 := by
        simpa using pt3_add_2 x y 0 1
      rw [h1, hper])
    (k 2)
  rw [hibp]
  ring

lemma fourierCoeff3D_iterated_partialDeriv3_0 {g : ClayNavierStokes.Space 3 → ℂ}
    (hg : ContDiff ℝ ∞ g) (hper : ClayNavierStokes.IsOnePeriodic g) (p : ℕ) (k : Freq3) :
    fourierCoeff3D ((partialDeriv3 0)^[p] g) k =
      (2 * Real.pi * Complex.I * (k 0 : ℂ)) ^ p * fourierCoeff3D g k := by
  induction p with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',
      fourierCoeff3D_partialDeriv3_0 (iterated_partialDeriv3_contDiff hg n)
        (iterated_partialDeriv3_isOnePeriodic hper n) k, ih]
    ring

lemma fourierCoeff3D_iterated_partialDeriv3_1 {g : ClayNavierStokes.Space 3 → ℂ}
    (hg : ContDiff ℝ ∞ g) (hper : ClayNavierStokes.IsOnePeriodic g) (p : ℕ) (k : Freq3) :
    fourierCoeff3D ((partialDeriv3 1)^[p] g) k =
      (2 * Real.pi * Complex.I * (k 1 : ℂ)) ^ p * fourierCoeff3D g k := by
  induction p with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',
      fourierCoeff3D_partialDeriv3_1 (iterated_partialDeriv3_contDiff hg n)
        (iterated_partialDeriv3_isOnePeriodic hper n) k, ih]
    ring

lemma fourierCoeff3D_iterated_partialDeriv3_2 {g : ClayNavierStokes.Space 3 → ℂ}
    (hg : ContDiff ℝ ∞ g) (hper : ClayNavierStokes.IsOnePeriodic g) (p : ℕ) (k : Freq3) :
    fourierCoeff3D ((partialDeriv3 2)^[p] g) k =
      (2 * Real.pi * Complex.I * (k 2 : ℂ)) ^ p * fourierCoeff3D g k := by
  induction p with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',
      fourierCoeff3D_partialDeriv3_2 (iterated_partialDeriv3_contDiff hg n)
        (iterated_partialDeriv3_isOnePeriodic hper n) k, ih]
    ring

/-! ## Rapid decay of 3D Fourier coefficients -/

lemma norm_fourierCoeff3D_bounded {g : ClayNavierStokes.Space 3 → ℂ} (hg : Continuous g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : Freq3, ‖fourierCoeff3D g k‖ ≤ C := by
  have hcomp : IsCompact (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hne : (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)).Nonempty := ⟨(0, 0, 0), by simp⟩
  have hcont : Continuous (fun z : ℝ × (ℝ × ℝ) => ‖g (pt3 z)‖) := hg.norm.comp continuous_pt3
  obtain ⟨z₀, _, hz₀⟩ := hcomp.exists_isMaxOn hne hcont.continuousOn
  let C : ℝ := ‖g (pt3 z₀)‖
  refine ⟨C, norm_nonneg _, fun k => ?_⟩
  unfold fourierCoeff3D
  have hmeas_univ : unitMeas3 Set.univ = 1 := by
    unfold unitMeas3
    rw [← Set.univ_prod_univ, Measure.prod_prod, ← Set.univ_prod_univ, Measure.prod_prod,
      unitMeasIoc_univ, mul_one, mul_one]
  have hbound : ∀ᵐ z ∂unitMeas3,
      ‖Complex.exp (-2 * Real.pi * Complex.I *
        ((k 0 : ℂ) * (z.1 : ℂ) + (k 1 : ℂ) * (z.2.1 : ℂ) + (k 2 : ℂ) * (z.2.2 : ℂ))) * g (pt3 z)‖ ≤ C := by
    unfold unitMeas3
    rw [Measure.prod_restrict, Measure.prod_restrict]
    filter_upwards [ae_restrict_mem
      (measurableSet_Ioc.prod (measurableSet_Ioc.prod measurableSet_Ioc))] with z hz
    rw [norm_mul]
    have hexp_norm :
        ‖Complex.exp (-2 * Real.pi * Complex.I *
          ((k 0 : ℂ) * (z.1 : ℂ) + (k 1 : ℂ) * (z.2.1 : ℂ) + (k 2 : ℂ) * (z.2.2 : ℂ)))‖ = 1 := by
      have harg : -2 * Real.pi * Complex.I *
          ((k 0 : ℂ) * (z.1 : ℂ) + (k 1 : ℂ) * (z.2.1 : ℂ) + (k 2 : ℂ) * (z.2.2 : ℂ)) =
          (((-2 * Real.pi * ((k 0 : ℝ) * z.1 + (k 1 : ℝ) * z.2.1 + (k 2 : ℝ) * z.2.2) : ℝ) : ℂ) *
            Complex.I) := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [hexp_norm, one_mul]
    exact hz₀ ⟨Ioc_subset_Icc_self hz.1, Ioc_subset_Icc_self hz.2.1, Ioc_subset_Icc_self hz.2.2⟩
  have hle := MeasureTheory.norm_integral_le_of_norm_le_const hbound
  have hreal : unitMeas3.real Set.univ = 1 := by
    rw [Measure.real_def, hmeas_univ, ENNReal.toReal_one]
  simpa [hreal] using hle

lemma sobolevWeight3_pow_le (m : ℕ) (k : Freq3) :
    sobolevWeight3 k ^ m ≤ 4 ^ m * (1 + (k 0 : ℝ) ^ (2 * m) + (k 1 : ℝ) ^ (2 * m) + (k 2 : ℝ) ^ (2 * m)) := by
  let M : ℝ := max (max (1 : ℝ) ((k 0 : ℝ) ^ 2)) (max ((k 1 : ℝ) ^ 2) ((k 2 : ℝ) ^ 2))
  have hM1 : (1 : ℝ) ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hM0 : (k 0 : ℝ) ^ 2 ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hM1' : (k 1 : ℝ) ^ 2 ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hM2 : (k 2 : ℝ) ^ 2 ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hmax : sobolevWeight3 k ≤ 4 * M := by
    unfold sobolevWeight3 freqNormSq3
    linarith
  have hpow : sobolevWeight3 k ^ m ≤ (4 * M) ^ m :=
    pow_le_pow_left₀ (sobolevWeight3_pos k).le hmax m
  rw [mul_pow] at hpow
  have h0' : 0 ≤ (k 0 : ℝ) ^ (2 * m) := by rw [pow_mul]; positivity
  have h1' : 0 ≤ (k 1 : ℝ) ^ (2 * m) := by rw [pow_mul]; positivity
  have h2' : 0 ≤ (k 2 : ℝ) ^ (2 * m) := by rw [pow_mul]; positivity
  have hmp : M ^ m ≤ 1 + (k 0 : ℝ) ^ (2 * m) + (k 1 : ℝ) ^ (2 * m) + (k 2 : ℝ) ^ (2 * m) := by
    dsimp only [M]
    rcases le_total (max (1 : ℝ) ((k 0 : ℝ) ^ 2)) (max ((k 1 : ℝ) ^ 2) ((k 2 : ℝ) ^ 2)) with hA | hA
    · rw [max_eq_right hA]
      rcases le_total ((k 1 : ℝ) ^ 2) ((k 2 : ℝ) ^ 2) with hB | hB
      · rw [max_eq_right hB, ← pow_mul]; linarith
      · rw [max_eq_left hB, ← pow_mul]; linarith
    · rw [max_eq_left hA]
      rcases le_total (1 : ℝ) ((k 0 : ℝ) ^ 2) with hB | hB
      · rw [max_eq_right hB, ← pow_mul]; linarith
      · rw [max_eq_left hB, one_pow]; linarith
  exact hpow.trans (mul_le_mul_of_nonneg_left hmp (by positivity))

lemma fourierCoeff3D_decay_bound {g : ClayNavierStokes.Space 3 → ℂ}
    (hg : ContDiff ℝ ∞ g) (hper : ClayNavierStokes.IsOnePeriodic g) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : Freq3, sobolevWeight3 k ^ p * ‖fourierCoeff3D g k‖ ≤ C := by
  obtain ⟨C0, hC0, hb0⟩ := norm_fourierCoeff3D_bounded hg.continuous
  obtain ⟨Cx, hCx, hbx⟩ := norm_fourierCoeff3D_bounded (iterated_partialDeriv3_contDiff (j := 0) hg (2 * p)).continuous
  obtain ⟨Cy, hCy, hby⟩ := norm_fourierCoeff3D_bounded (iterated_partialDeriv3_contDiff (j := 1) hg (2 * p)).continuous
  obtain ⟨Cz, hCz, hbz⟩ := norm_fourierCoeff3D_bounded (iterated_partialDeriv3_contDiff (j := 2) hg (2 * p)).continuous
  refine ⟨4 ^ p * (C0 + Cx + Cy + Cz), by positivity, fun k => ?_⟩
  have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hcoord : ∀ (n : ℤ) (B : ℝ),
      ‖(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) ^ (2 * p) * fourierCoeff3D g k‖ ≤ B →
      (n : ℝ) ^ (2 * p) * ‖fourierCoeff3D g k‖ ≤ B := by
    intro n B hnorm
    rw [norm_mul, norm_pow] at hnorm
    have hfac : ‖2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)‖ = (2 * Real.pi) * |(n : ℝ)| := by
      simp [abs_of_pos Real.pi_pos]
    rw [hfac, mul_pow] at hnorm
    have hpow_ge : (1 : ℝ) ≤ (2 * Real.pi) ^ (2 * p) := one_le_pow₀ hpi
    have habs_eq : |(n : ℝ)| ^ (2 * p) = (n : ℝ) ^ (2 * p) := by
      rw [pow_mul, sq_abs, ← pow_mul]
    rw [habs_eq] at hnorm
    have hnn : 0 ≤ (n : ℝ) ^ (2 * p) * ‖fourierCoeff3D g k‖ := by
      rw [pow_mul]; positivity
    nlinarith
  have hkx : (k 0 : ℝ) ^ (2 * p) * ‖fourierCoeff3D g k‖ ≤ Cx := by
    apply hcoord
    rw [← fourierCoeff3D_iterated_partialDeriv3_0 hg hper (2 * p) k]
    exact hbx k
  have hky : (k 1 : ℝ) ^ (2 * p) * ‖fourierCoeff3D g k‖ ≤ Cy := by
    apply hcoord
    rw [← fourierCoeff3D_iterated_partialDeriv3_1 hg hper (2 * p) k]
    exact hby k
  have hkz : (k 2 : ℝ) ^ (2 * p) * ‖fourierCoeff3D g k‖ ≤ Cz := by
    apply hcoord
    rw [← fourierCoeff3D_iterated_partialDeriv3_2 hg hper (2 * p) k]
    exact hbz k
  have h1 : 1 * ‖fourierCoeff3D g k‖ ≤ C0 := by simpa using hb0 k
  have hsum := sobolevWeight3_pow_le p k
  calc sobolevWeight3 k ^ p * ‖fourierCoeff3D g k‖
      ≤ 4 ^ p * (1 + (k 0 : ℝ) ^ (2 * p) + (k 1 : ℝ) ^ (2 * p) + (k 2 : ℝ) ^ (2 * p)) *
          ‖fourierCoeff3D g k‖ :=
        mul_le_mul_of_nonneg_right hsum (norm_nonneg _)
    _ = 4 ^ p * (1 * ‖fourierCoeff3D g k‖ + (k 0 : ℝ) ^ (2 * p) * ‖fourierCoeff3D g k‖ +
          (k 1 : ℝ) ^ (2 * p) * ‖fourierCoeff3D g k‖ + (k 2 : ℝ) ^ (2 * p) * ‖fourierCoeff3D g k‖) := by ring
    _ ≤ 4 ^ p * (C0 + Cx + Cy + Cz) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith

lemma fourierCoeff3D_summable {g : ClayNavierStokes.Space 3 → ℂ}
    (hg : ContDiff ℝ ∞ g) (hper : ClayNavierStokes.IsOnePeriodic g) :
    Summable (fourierCoeff3D g) := by
  obtain ⟨C, _, hb⟩ := fourierCoeff3D_decay_bound hg hper 2
  refine Summable.of_norm_bounded (g := fun k : Freq3 => C * sobolevWeight3 k ^ (-2 : ℝ))
    (summable_sobolevWeight3_neg_two.mul_left C) (fun k => ?_)
  have hw := sobolevWeight3_pos k
  have hw2 : 0 < sobolevWeight3 k ^ (2 : ℕ) := pow_pos hw 2
  have hneg : sobolevWeight3 k ^ (-2 : ℝ) = (sobolevWeight3 k ^ (2 : ℕ))⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hw.le, Real.rpow_natCast]
  rw [hneg, ← div_eq_mul_inv, le_div_iff₀ hw2, mul_comm]
  exact hb k

lemma fourierCoeff3D_summable_weighted_sq {g : ClayNavierStokes.Space 3 → ℂ}
    (hg : ContDiff ℝ ∞ g) (hper : ClayNavierStokes.IsOnePeriodic g) (m : ℕ) :
    Summable fun k : Freq3 => sobolevWeight3 k ^ (m : ℝ) * ‖fourierCoeff3D g k‖ ^ 2 := by
  obtain ⟨C, _, hb⟩ := fourierCoeff3D_decay_bound hg hper (m + 1)
  refine Summable.of_nonneg_of_le
    (fun k => mul_nonneg (Real.rpow_nonneg (sobolevWeight3_pos k).le _) (sq_nonneg _))
    (fun k => ?_) (summable_sobolevWeight3_neg_two.mul_left (C ^ 2))
  have hw := one_le_sobolevWeight3 k
  have hwpos := sobolevWeight3_pos k
  have hsq : sobolevWeight3 k ^ (2 * m + 2) * ‖fourierCoeff3D g k‖ ^ 2 ≤ C ^ 2 := by
    have h1 : (sobolevWeight3 k ^ (m + 1) * ‖fourierCoeff3D g k‖) ^ 2 ≤ C ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (pow_nonneg hwpos.le _) (norm_nonneg _)) (hb k) 2
    rw [mul_pow, ← pow_mul] at h1
    have hexp : (m + 1) * 2 = 2 * m + 2 := by omega
    rwa [hexp] at h1
  have hneg : sobolevWeight3 k ^ (-2 : ℝ) = (sobolevWeight3 k ^ (2 : ℕ))⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hwpos.le, Real.rpow_natCast]
  rw [hneg, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hwpos 2), Real.rpow_natCast]
  have hpow_le : sobolevWeight3 k ^ m * sobolevWeight3 k ^ 2 ≤ sobolevWeight3 k ^ (2 * m + 2) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hw (by omega)
  calc sobolevWeight3 k ^ m * ‖fourierCoeff3D g k‖ ^ 2 * sobolevWeight3 k ^ 2
      = (sobolevWeight3 k ^ m * sobolevWeight3 k ^ 2) * ‖fourierCoeff3D g k‖ ^ 2 := by ring
    _ ≤ sobolevWeight3 k ^ (2 * m + 2) * ‖fourierCoeff3D g k‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hpow_le (sq_nonneg _)
    _ ≤ C ^ 2 := hsq

/-! ## Reality & Divergence-free on 3D Fourier coefficients -/

lemma fourierCoeff3D_real {f : ClayNavierStokes.Space 3 → ℝ} (k : Freq3) :
    fourierCoeff3D (fun x => (f x : ℂ)) (-k) = star (fourierCoeff3D (fun x => (f x : ℂ)) k) := by
  unfold fourierCoeff3D
  rw [Complex.star_def, ← integral_conj]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2
  simp only [Pi.neg_apply, Int.cast_neg, map_mul, map_add, map_neg, map_ofNat,
    Complex.conj_ofReal, Complex.conj_I, map_intCast]
  ring

lemma divergence_eq_sum_partialDeriv3 {u₀ : ClayNavierStokes.Space 3 → ClayNavierStokes.Space 3}
    (hu₀ : ContDiff ℝ ∞ u₀) (x : ClayNavierStokes.Space 3) :
    (ClayNavierStokes.divergence u₀ x : ℂ) =
      partialDeriv3 0 (fun y => (u₀ y 0 : ℂ)) x +
      partialDeriv3 1 (fun y => (u₀ y 1 : ℂ)) x +
      partialDeriv3 2 (fun y => (u₀ y 2 : ℂ)) x := by
  have htr : ClayNavierStokes.divergence u₀ x =
      (fderiv ℝ u₀ x (EuclideanSpace.single 0 1)) 0 +
      (fderiv ℝ u₀ x (EuclideanSpace.single 1 1)) 1 +
      (fderiv ℝ u₀ x (EuclideanSpace.single 2 1)) 2 := by
    unfold ClayNavierStokes.divergence
    let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace, Fin.sum_univ_three]
    simp [b, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]
  have hcomp : ∀ j : Fin 3,
      partialDeriv3 j (fun y => (u₀ y j : ℂ)) x = ((fderiv ℝ u₀ x (EuclideanSpace.single j 1)) j : ℂ) := by
    intro j
    unfold partialDeriv3
    have hproj : HasFDerivAt (fun y : ClayNavierStokes.Space 3 => (u₀ y j : ℂ))
        ((Complex.ofRealCLM.comp (EuclideanSpace.proj j)).comp (fderiv ℝ u₀ x)) x :=
      ((Complex.ofRealCLM.comp (EuclideanSpace.proj j)).hasFDerivAt).comp x
        ((hu₀.differentiable (by simp) x).hasFDerivAt)
    rw [hproj.fderiv]
    simp
  rw [htr, Complex.ofReal_add, Complex.ofReal_add, hcomp 0, hcomp 1, hcomp 2]

/-! ## Descent to `UnitAddTorus (Fin 3)` and pointwise Fourier inversion -/

/-- Lift a 1-periodic function `Space 3 → ℂ` to `UnitAddTorus (Fin 3)`. -/
noncomputable def liftTorus3 (g : ClayNavierStokes.Space 3 → ℂ) (z : UnitAddTorus (Fin 3)) : ℂ :=
  g (pt3 (Quotient.out (z 0), Quotient.out (z 1), Quotient.out (z 2)))

lemma liftTorus3_mk {g : ClayNavierStokes.Space 3 → ℂ} (hper : ClayNavierStokes.IsOnePeriodic g)
    (x : Fin 3 → ℝ) :
    liftTorus3 g (fun i => (x i : AddCircle (1 : ℝ))) = g (pt3 (x 0, x 1, x 2)) := by
  unfold liftTorus3
  have hrel : ∀ i : Fin 3, ∃ m : ℤ, Quotient.out ((x i : AddCircle (1 : ℝ))) = x i + (m : ℝ) := by
    intro i
    have heq : ((Quotient.out (x i : AddCircle (1 : ℝ)) : ℝ) : AddCircle (1 : ℝ)) = (x i : AddCircle (1 : ℝ)) :=
      Quotient.out_eq _
    rw [QuotientAddGroup.eq] at heq
    rcases AddSubgroup.mem_zmultiples_iff.mp heq with ⟨m, hm⟩
    refine ⟨-m, ?_⟩
    simp only [zsmul_eq_mul, mul_one, Int.cast_neg] at hm ⊢
    linarith
  obtain ⟨m0, hm0⟩ := hrel 0
  obtain ⟨m1, hm1⟩ := hrel 1
  obtain ⟨m2, hm2⟩ := hrel 2
  rw [hm0, hm1, hm2]
  have hpt : pt3 (x 0 + (m0 : ℝ), x 1 + (m1 : ℝ), x 2 + (m2 : ℝ)) =
      pt3 (x 0, x 1, x 2) + (m0 : ℝ) • EuclideanSpace.single 0 1 +
      (m1 : ℝ) • EuclideanSpace.single 1 1 + (m2 : ℝ) • EuclideanSpace.single 2 1 := by
    ext i; fin_cases i <;> simp [pt3]
  rw [hpt]
  exact isOnePeriodic_add_freq3 hper (pt3 (x 0, x 1, x 2)) ![m0, m1, m2]

lemma continuous_liftTorus3 {g : ClayNavierStokes.Space 3 → ℂ} (hg : Continuous g)
    (hper : ClayNavierStokes.IsOnePeriodic g) : Continuous (liftTorus3 g) := by
  let q : (Fin 3 → ℝ) → UnitAddTorus (Fin 3) := fun x i => (x i : AddCircle (1 : ℝ))
  have hq_open : IsOpenMap q := by
    let e₁ : (Fin 3 → ℝ) ≃ₜ ℝ × (ℝ × ℝ) :=
      { toFun := fun x => (x 0, (x 1, x 2))
        invFun := fun p => ![p.1, p.2.1, p.2.2]
        left_inv := fun x => by ext i; fin_cases i <;> rfl
        right_inv := fun ⟨_, _, _⟩ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by
          refine continuous_pi fun i => ?_
          fin_cases i
          · exact continuous_fst
          · exact continuous_fst.comp continuous_snd
          · exact continuous_snd.comp continuous_snd }
    let e₂ : UnitAddTorus (Fin 3) ≃ₜ AddCircle (1 : ℝ) × (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) :=
      { toFun := fun z => (z 0, (z 1, z 2))
        invFun := fun p => ![p.1, p.2.1, p.2.2]
        left_inv := fun z => by ext i; fin_cases i <;> rfl
        right_inv := fun ⟨_, _, _⟩ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by
          refine continuous_pi fun i => ?_
          fin_cases i
          · exact continuous_fst
          · exact continuous_fst.comp continuous_snd
          · exact continuous_snd.comp continuous_snd }
    have hcomp : q = e₂.symm ∘ Prod.map (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ))
        (Prod.map (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ))
          (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ))) ∘ e₁ := by
      funext x; ext i; fin_cases i <;> rfl
    rw [hcomp]
    exact e₂.symm.isOpenMap.comp
      ((QuotientAddGroup.isOpenMap_coe.prodMap
        (QuotientAddGroup.isOpenMap_coe.prodMap QuotientAddGroup.isOpenMap_coe)).comp e₁.isOpenMap)
  have hq_surj : Function.Surjective q := fun z =>
    ⟨fun i => Quotient.out (z i), funext fun i => Quotient.out_eq (z i)⟩
  have hq_quot : Topology.IsQuotientMap q :=
    hq_open.isQuotientMap (continuous_pi fun i =>
      (QuotientAddGroup.continuous_mk).comp (continuous_apply i)) hq_surj
  rw [hq_quot.continuous_iff]
  have hcomp : liftTorus3 g ∘ q = fun x : Fin 3 → ℝ => g (pt3 (x 0, x 1, x 2)) :=
    funext fun x => liftTorus3_mk hper x
  rw [hcomp]
  have hpt := continuous_pt3
  fun_prop

lemma mFourier_apply_coe3 (k : Freq3) (x : Fin 3 → ℝ) :
    UnitAddTorus.mFourier k (fun i => (x i : AddCircle (1 : ℝ))) =
      Complex.exp (2 * Real.pi * Complex.I *
        ((k 0 : ℂ) * (x 0 : ℂ) + (k 1 : ℂ) * (x 1 : ℂ) + (k 2 : ℂ) * (x 2 : ℂ))) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Fin.prod_univ_three,
    AddCircle.fourier_coe_apply, Complex.ofReal_one, div_one, ← Complex.exp_add]
  congr 1
  ring

lemma mFourierCoeff_liftTorus3_eq {g : ClayNavierStokes.Space 3 → ℂ}
    (hper : ClayNavierStokes.IsOnePeriodic g) (k : Freq3) :
    UnitAddTorus.mFourierCoeff (liftTorus3 g) k = fourierCoeff3D g k := by
  rw [UnitAddTorus.mFourierCoeff_eq_integral _ k (fun _ => (0 : ℝ))]
  simp only [zero_add, smul_eq_mul]
  let e₀ : (Fin 3 → ℝ) ≃ᵐ ℝ × (Fin 2 → ℝ) := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  let e₁ : ℝ × (Fin 2 → ℝ) ≃ᵐ ℝ × (ℝ × ℝ) := (MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow
  let e : ℝ × (ℝ × ℝ) ≃ᵐ (Fin 3 → ℝ) := (e₀.trans e₁).symm
  have he₀ : MeasurePreserving e₀ volume volume :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have he₁ : MeasurePreserving e₁ volume volume :=
    (MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ)
  have he : MeasurePreserving e volume volume := (he₁.comp he₀).symm
  have he0 : ∀ z : ℝ × (ℝ × ℝ), e z 0 = z.1 := fun _ => rfl
  have he1 : ∀ z : ℝ × (ℝ × ℝ), e z 1 = z.2.1 := fun _ => rfl
  have he2 : ∀ z : ℝ × (ℝ × ℝ), e z 2 = z.2.2 := fun _ => rfl
  rw [← he.setIntegral_preimage_emb e.measurableEmbedding]
  have hpre : e ⁻¹' {x : Fin 3 → ℝ | ∀ i, x i ∈ Ioc (0 : ℝ) 1} =
      Ioc (0 : ℝ) 1 ×ˢ (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1) := by
    ext z
    simp only [mem_preimage, mem_ofPred_eq, mem_prod]
    constructor
    · intro h
      exact ⟨he0 z ▸ h 0, he1 z ▸ h 1, he2 z ▸ h 2⟩
    · rintro ⟨h0, h1, h2⟩ i
      fin_cases i
      · exact (he0 z).symm ▸ h0
      · exact (he1 z).symm ▸ h1
      · exact (he2 z).symm ▸ h2
  rw [hpre]
  unfold fourierCoeff3D unitMeas3
  rw [Measure.prod_restrict, Measure.prod_restrict]
  refine setIntegral_congr_fun
    (measurableSet_Ioc.prod (measurableSet_Ioc.prod measurableSet_Ioc)) fun z _ => ?_
  rw [mFourier_apply_coe3, liftTorus3_mk hper, he0, he1, he2]
  simp only [Pi.neg_apply, Int.cast_neg]
  congr 2
  ring

lemma hasSum_fourier3_of_smooth_periodic {g : ClayNavierStokes.Space 3 → ℂ}
    (hg : ContDiff ℝ ∞ g) (hper : ClayNavierStokes.IsOnePeriodic g) (x : ClayNavierStokes.Space 3) :
    HasSum (fun k : Freq3 => fourierCoeff3D g k *
      Complex.exp (2 * Real.pi * Complex.I *
        ((k 0 : ℂ) * (x 0 : ℂ) + (k 1 : ℂ) * (x 1 : ℂ) + (k 2 : ℂ) * (x 2 : ℂ)))) (g x) := by
  let G : C(UnitAddTorus (Fin 3), ℂ) := ⟨liftTorus3 g, continuous_liftTorus3 hg.continuous hper⟩
  have hcoeff : UnitAddTorus.mFourierCoeff G = fourierCoeff3D g :=
    funext fun k => mFourierCoeff_liftTorus3_eq hper k
  have hsum_coeff : Summable (UnitAddTorus.mFourierCoeff G) := by
    rw [hcoeff]; exact fourierCoeff3D_summable hg hper
  have hpoint := UnitAddTorus.hasSum_mFourier_series_apply_of_summable hsum_coeff
    (fun i : Fin 3 => (x i : AddCircle (1 : ℝ)))
  have hval : G (fun i : Fin 3 => (x i : AddCircle (1 : ℝ))) = g x := by
    change liftTorus3 g (fun i => (x i : AddCircle (1 : ℝ))) = g x
    rw [liftTorus3_mk hper]
    congr 1
    ext i; fin_cases i <;> simp [pt3]
  rw [hval] at hpoint
  refine hpoint.congr_fun fun k => ?_
  simp only [smul_eq_mul, hcoeff, mFourier_apply_coe3]

end FourierBridge3

open FourierBridge3

/-- M8, and the modes are the Fourier coefficients of the components. -/
theorem initial_data_to_modes3_coeff {u₀ : ClayNavierStokes.Space 3 → ClayNavierStokes.Space 3}
    (hu₀ : ClayNavierStokes.InitialVelocityConditionPeriodic u₀) :
    ∃ m₀ : Mode3, (∀ k i, m₀ k i = fourierCoeff3D (fun x => (u₀ x i : ℂ)) k) ∧ RapidDecay3 m₀ ∧
      IsRealMode3 m₀ ∧ IsDivFreeMode3 m₀ ∧ ∀ x, evalMode3 m₀ x = u₀ x := by
  let g : Fin 3 → ClayNavierStokes.Space 3 → ℂ := fun i x => (u₀ x i : ℂ)
  have hg_smooth : ∀ i : Fin 3, ContDiff ℝ ∞ (g i) := fun i =>
    Complex.ofRealCLM.contDiff.comp ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hu₀.smooth)
  have hg_per : ∀ i : Fin 3, ClayNavierStokes.IsOnePeriodic (g i) := fun i x j => by
    simp [g, hu₀.isOnePeriodic x j]
  let m₀ : Mode3 := fun k i => fourierCoeff3D (g i) k
  refine ⟨m₀, fun _ _ => rfl, ?_, ?_, ?_, ?_⟩
  · -- RapidDecay3 m₀
    intro m
    unfold MemH3 vecNormSq3
    have h0 := fourierCoeff3D_summable_weighted_sq (hg_smooth 0) (hg_per 0) m
    have h1 := fourierCoeff3D_summable_weighted_sq (hg_smooth 1) (hg_per 1) m
    have h2 := fourierCoeff3D_summable_weighted_sq (hg_smooth 2) (hg_per 2) m
    simpa [mul_add, m₀] using (h0.add h1).add h2
  · -- IsRealMode3 m₀
    intro k i
    exact fourierCoeff3D_real k
  · -- IsDivFreeMode3 m₀
    intro k
    have hdiv0 : ∀ x, partialDeriv3 0 (g 0) x + partialDeriv3 1 (g 1) x + partialDeriv3 2 (g 2) x = 0 := by
      intro x
      rw [← divergence_eq_sum_partialDeriv3 hu₀.smooth x, hu₀.div_free x, Complex.ofReal_zero]
    have hzero : fourierCoeff3D (fun x => partialDeriv3 0 (g 0) x + partialDeriv3 1 (g 1) x +
        partialDeriv3 2 (g 2) x) k = 0 := by
      simp [fourierCoeff3D, hdiv0]
    have hint : ∀ j : Fin 3, Integrable (fun z : ℝ × (ℝ × ℝ) =>
        Complex.exp (-2 * Real.pi * Complex.I *
          ((k 0 : ℂ) * (z.1 : ℂ) + (k 1 : ℂ) * (z.2.1 : ℂ) + (k 2 : ℂ) * (z.2.2 : ℂ))) *
          partialDeriv3 j (g j) (pt3 z)) unitMeas3 := fun j =>
      integrable_cube_Ioc (by
        have hpt := continuous_pt3
        have hc := (partialDeriv3_contDiff (j := j) (hg_smooth j)).continuous
        fun_prop)
    have hadd : fourierCoeff3D (fun x => partialDeriv3 0 (g 0) x + partialDeriv3 1 (g 1) x +
        partialDeriv3 2 (g 2) x) k =
        fourierCoeff3D (partialDeriv3 0 (g 0)) k +
        fourierCoeff3D (partialDeriv3 1 (g 1)) k +
        fourierCoeff3D (partialDeriv3 2 (g 2)) k := by
      unfold fourierCoeff3D
      let F : Fin 3 → ℝ × (ℝ × ℝ) → ℂ := fun j z =>
        Complex.exp (-2 * Real.pi * Complex.I *
          ((k 0 : ℂ) * (z.1 : ℂ) + (k 1 : ℂ) * (z.2.1 : ℂ) + (k 2 : ℂ) * (z.2.2 : ℂ))) *
          partialDeriv3 j (g j) (pt3 z)
      have hintF : ∀ j : Fin 3, Integrable (F j) unitMeas3 := hint
      have hcongr : (fun z => Complex.exp (-2 * Real.pi * Complex.I *
          ((k 0 : ℂ) * (z.1 : ℂ) + (k 1 : ℂ) * (z.2.1 : ℂ) + (k 2 : ℂ) * (z.2.2 : ℂ))) *
          (partialDeriv3 0 (g 0) (pt3 z) + partialDeriv3 1 (g 1) (pt3 z) + partialDeriv3 2 (g 2) (pt3 z))) =
          fun z => (F 0 z + F 1 z) + F 2 z := by
        funext z; simp only [F]; ring
      have h12 : Integrable (fun z => F 0 z + F 1 z) unitMeas3 := (hintF 0).add (hintF 1)
      rw [hcongr, integral_add h12 (hintF 2), integral_add (hintF 0) (hintF 1)]
    rw [hadd, fourierCoeff3D_partialDeriv3_0 (hg_smooth 0) (hg_per 0) k,
      fourierCoeff3D_partialDeriv3_1 (hg_smooth 1) (hg_per 1) k,
      fourierCoeff3D_partialDeriv3_2 (hg_smooth 2) (hg_per 2) k] at hzero
    have hfac : (2 * (Real.pi : ℂ) * Complex.I) *
        ((k 0 : ℂ) * m₀ k 0 + (k 1 : ℂ) * m₀ k 1 + (k 2 : ℂ) * m₀ k 2) = 0 := by
      dsimp only [m₀]
      linear_combination hzero
    have hne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
    exact (mul_eq_zero.mp hfac).resolve_left hne
  · -- ∀ x, evalMode3 m₀ x = u₀ x
    intro x
    ext i
    change (∑' k : Freq3, fourierCoeff3D (g i) k *
      Complex.exp (2 * Real.pi * Complex.I *
        ((k 0 : ℂ) * (x 0 : ℂ) + (k 1 : ℂ) * (x 1 : ℂ) + (k 2 : ℂ) * (x 2 : ℂ)))).re = u₀ x i
    have hsum := hasSum_fourier3_of_smooth_periodic (hg_smooth i) (hg_per i) x
    rw [hsum.tsum_eq]
    simp [g]

/-- **M8:** Smooth 1-periodic divergence-free 3D initial data yield rapid-decay real divergence-free modes. -/
theorem initial_data_to_modes3 {u₀ : ClayNavierStokes.Space 3 → ClayNavierStokes.Space 3}
    (hu₀ : ClayNavierStokes.InitialVelocityConditionPeriodic u₀) :
    ∃ m₀ : Mode3, RapidDecay3 m₀ ∧ IsRealMode3 m₀ ∧ IsDivFreeMode3 m₀ ∧
      ∀ x, evalMode3 m₀ x = u₀ x := by
  obtain ⟨m₀, -, h⟩ := initial_data_to_modes3_coeff hu₀
  exact ⟨m₀, h⟩

end LeanBoard.NS3D
