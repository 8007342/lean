import Mathlib
import LeanBoard.NS2D.Defs
import LeanBoard.NS2D.SobolevTorus

/-!
# L11: Fourier–Smooth Periodic Bridge on the 2-Torus `𝕋² = (ℝ/ℤ)²`

Proves `initial_data_to_modes` (L11a of `plan/ns-2d.md` / `LeanBoard/Drafts/NS2D.lean`):
every smooth 1-periodic divergence-free initial velocity field `u₀ : Space 2 → Space 2`
yields rapidly decaying, real, divergence-free Fourier modes `m₀ : Mode2` whose Fourier
series `evalMode m₀` reproduces `u₀` pointwise everywhere.
-/

open MeasureTheory Set Filter Topology Complex
open scoped BigOperators ContDiff Laplacian

namespace LeanBoard.NS2D

namespace FourierBridge

/-- Point in `Space 2` from a pair of real coordinates. -/
noncomputable def pt (z : ℝ × ℝ) : ClayNavierStokes.Space 2 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![z.1, z.2]

@[simp] lemma pt_apply_zero (z : ℝ × ℝ) : pt z 0 = z.1 := by simp [pt]
@[simp] lemma pt_apply_one (z : ℝ × ℝ) : pt z 1 = z.2 := by simp [pt]

lemma pt_eq_add_smul (z : ℝ × ℝ) :
    pt z = z.1 • EuclideanSpace.single 0 1 + z.2 • EuclideanSpace.single 1 1 := by
  ext i; fin_cases i <;> simp [pt]

lemma continuous_pt : Continuous pt := by
  rw [show pt = fun z : ℝ × ℝ => z.1 • EuclideanSpace.single 0 1 + z.2 • EuclideanSpace.single 1 1 from
    funext pt_eq_add_smul]
  fun_prop

lemma pt_add_fst (x y h : ℝ) : pt (x + h, y) = pt (x, y) + h • EuclideanSpace.single 0 1 := by
  ext i; fin_cases i <;> simp [pt]

lemma pt_add_snd (x y h : ℝ) : pt (x, y + h) = pt (x, y) + h • EuclideanSpace.single 1 1 := by
  ext i; fin_cases i <;> simp [pt]

/-- Lebesgue measure restricted to `(0, 1]`. -/
noncomputable abbrev unitMeasIoc : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)

lemma unitMeasIoc_univ : unitMeasIoc Set.univ = 1 := by
  simp [unitMeasIoc]

/-- Complex-valued 2D Fourier coefficient over `(0, 1]²`. -/
noncomputable def fourierCoeff2D (g : ClayNavierStokes.Space 2 → ℂ) (k : Freq) : ℂ :=
  ∫ z, Complex.exp (-2 * Real.pi * Complex.I * ((k 0 : ℂ) * (z.1 : ℂ) + (k 1 : ℂ) * (z.2 : ℂ))) *
    g (pt z) ∂(unitMeasIoc.prod unitMeasIoc)

/-- Coordinate partial derivative `∂_j g` of a function `Space 2 → ℂ`. -/
noncomputable def partialDeriv (j : Fin 2) (g : ClayNavierStokes.Space 2 → ℂ)
    (x : ClayNavierStokes.Space 2) : ℂ :=
  fderiv ℝ g x (EuclideanSpace.single j 1)

/-! ## Periodicity and differentiation helpers -/

lemma isOnePeriodic_add_zsmul {α : Sort*} {g : ClayNavierStokes.Space 2 → α}
    (hg : ClayNavierStokes.IsOnePeriodic g) (x : ClayNavierStokes.Space 2) (i : Fin 2) (m : ℤ) :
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

lemma isOnePeriodic_add_freq {α : Sort*} {g : ClayNavierStokes.Space 2 → α}
    (hg : ClayNavierStokes.IsOnePeriodic g) (x : ClayNavierStokes.Space 2) (m : Freq) :
    g (x + (m 0 : ℝ) • EuclideanSpace.single 0 1 + (m 1 : ℝ) • EuclideanSpace.single 1 1) = g x := by
  rw [isOnePeriodic_add_zsmul hg, isOnePeriodic_add_zsmul hg]

lemma partialDeriv_contDiff {j : Fin 2} {g : ClayNavierStokes.Space 2 → ℂ}
    (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (partialDeriv j g) := by
  unfold partialDeriv
  exact (hg.fderiv_right (by simp)).clm_apply contDiff_const

lemma partialDeriv_isOnePeriodic {j : Fin 2} {g : ClayNavierStokes.Space 2 → ℂ}
    (hg : ClayNavierStokes.IsOnePeriodic g) : ClayNavierStokes.IsOnePeriodic (partialDeriv j g) := by
  intro x i
  unfold partialDeriv
  have heq : (fun y => g (y + EuclideanSpace.single i 1)) = g := funext fun y => hg y i
  have hfd : fderiv ℝ g (x + EuclideanSpace.single i 1) = fderiv ℝ g x := by
    rw [← fderiv_comp_add_right, heq]
  rw [hfd]

lemma iterated_partialDeriv_contDiff {j : Fin 2} {g : ClayNavierStokes.Space 2 → ℂ}
    (hg : ContDiff ℝ ∞ g) (p : ℕ) : ContDiff ℝ ∞ ((partialDeriv j)^[p] g) := by
  induction p with
  | zero => simpa using hg
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact partialDeriv_contDiff ih

lemma iterated_partialDeriv_isOnePeriodic {j : Fin 2} {g : ClayNavierStokes.Space 2 → ℂ}
    (hg : ClayNavierStokes.IsOnePeriodic g) (p : ℕ) :
    ClayNavierStokes.IsOnePeriodic ((partialDeriv j)^[p] g) := by
  induction p with
  | zero => simpa using hg
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact partialDeriv_isOnePeriodic ih

lemma hasDerivAt_pt_fst {g : ClayNavierStokes.Space 2 → ℂ} (hg : ContDiff ℝ ∞ g) (x y : ℝ) :
    HasDerivAt (fun s => g (pt (s, y))) (partialDeriv 0 g (pt (x, y))) x := by
  have h1 : HasFDerivAt g (fderiv ℝ g (pt (x, y))) (pt (x, y)) :=
    (hg.differentiable (by simp) _).hasFDerivAt
  have h2 : HasDerivAt (fun s : ℝ => pt (s, y)) (EuclideanSpace.single 0 1) x := by
    have hlin : (fun s : ℝ => pt (s, y)) =
        fun s : ℝ => s • EuclideanSpace.single 0 1 + y • EuclideanSpace.single 1 1 :=
      funext fun s => pt_eq_add_smul (s, y)
    rw [hlin]
    simpa using ((hasDerivAt_id x).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add_const
      (y • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  exact h1.comp_hasDerivAt x h2

lemma hasDerivAt_pt_snd {g : ClayNavierStokes.Space 2 → ℂ} (hg : ContDiff ℝ ∞ g) (x y : ℝ) :
    HasDerivAt (fun s => g (pt (x, s))) (partialDeriv 1 g (pt (x, y))) y := by
  have h1 : HasFDerivAt g (fderiv ℝ g (pt (x, y))) (pt (x, y)) :=
    (hg.differentiable (by simp) _).hasFDerivAt
  have h2 : HasDerivAt (fun s : ℝ => pt (x, s)) (EuclideanSpace.single 1 1) y := by
    have hlin : (fun s : ℝ => pt (x, s)) =
        fun s : ℝ => x • EuclideanSpace.single 0 1 + s • EuclideanSpace.single 1 1 :=
      funext fun s => pt_eq_add_smul (x, s)
    rw [hlin]
    simpa using ((hasDerivAt_id y).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).const_add
      (x • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
  exact h1.comp_hasDerivAt y h2

/-! ## Integration by parts on `(0, 1]` and Fourier-derivative identities -/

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
  have hu1 : u 1 = 1 := by
    simpa [u, a] using exp_neg_two_pi_I_int n
  have hu0 : u 0 = 1 := by simp [u]
  have hbdry : u 1 * h 1 - u 0 * h 0 = 0 := by rw [hu1, hu0, hper]; ring
  rw [hbdry, zero_sub] at hibp
  have hpull : ∫ t in (0 : ℝ)..1, u' t * h t =
      a * ∫ t in (0 : ℝ)..1, u t * h t := by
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

lemma fourierCoeff2D_eq_iterated_xy {g : ClayNavierStokes.Space 2 → ℂ} (hg : Continuous g) (k : Freq) :
    fourierCoeff2D g k =
      ∫ y in (0 : ℝ)..1, Complex.exp (-2 * Real.pi * Complex.I * (k 1 : ℂ) * (y : ℂ)) *
        (∫ x in (0 : ℝ)..1, Complex.exp (-2 * Real.pi * Complex.I * (k 0 : ℂ) * (x : ℂ)) * g (pt (x, y))) := by
  let F : ℝ × ℝ → ℂ := fun z =>
    Complex.exp (-2 * Real.pi * Complex.I * ((k 0 : ℂ) * (z.1 : ℂ) + (k 1 : ℂ) * (z.2 : ℂ))) * g (pt z)
  have hF : Continuous F := by
    unfold F
    have hpt := continuous_pt
    fun_prop
  have hint := integrable_square_Ioc hF
  change ∫ z, F z ∂(unitMeasIoc.prod unitMeasIoc) = _
  rw [MeasureTheory.integral_prod F hint, MeasureTheory.integral_integral_swap hint]
  simp only [unitMeasIoc, ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  refine intervalIntegral.integral_congr fun y _ => ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ => ?_
  dsimp only [F]
  have hexp : -2 * (Real.pi : ℂ) * Complex.I * ((k 0 : ℂ) * (x : ℂ) + (k 1 : ℂ) * (y : ℂ)) =
      (-2 * (Real.pi : ℂ) * Complex.I * (k 1 : ℂ) * (y : ℂ)) +
      (-2 * (Real.pi : ℂ) * Complex.I * (k 0 : ℂ) * (x : ℂ)) := by ring
  rw [hexp, Complex.exp_add]
  ring

lemma fourierCoeff2D_eq_iterated_yx {g : ClayNavierStokes.Space 2 → ℂ} (hg : Continuous g) (k : Freq) :
    fourierCoeff2D g k =
      ∫ x in (0 : ℝ)..1, Complex.exp (-2 * Real.pi * Complex.I * (k 0 : ℂ) * (x : ℂ)) *
        (∫ y in (0 : ℝ)..1, Complex.exp (-2 * Real.pi * Complex.I * (k 1 : ℂ) * (y : ℂ)) * g (pt (x, y))) := by
  let F : ℝ × ℝ → ℂ := fun z =>
    Complex.exp (-2 * Real.pi * Complex.I * ((k 0 : ℂ) * (z.1 : ℂ) + (k 1 : ℂ) * (z.2 : ℂ))) * g (pt z)
  have hF : Continuous F := by
    unfold F
    have hpt := continuous_pt
    fun_prop
  have hint := integrable_square_Ioc hF
  change ∫ z, F z ∂(unitMeasIoc.prod unitMeasIoc) = _
  rw [MeasureTheory.integral_prod F hint]
  simp only [unitMeasIoc, ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun y _ => ?_
  dsimp only [F]
  have hexp : -2 * (Real.pi : ℂ) * Complex.I * ((k 0 : ℂ) * (x : ℂ) + (k 1 : ℂ) * (y : ℂ)) =
      (-2 * (Real.pi : ℂ) * Complex.I * (k 0 : ℂ) * (x : ℂ)) +
      (-2 * (Real.pi : ℂ) * Complex.I * (k 1 : ℂ) * (y : ℂ)) := by ring
  rw [hexp, Complex.exp_add]
  ring

lemma fourierCoeff2D_partialDeriv_zero {g : ClayNavierStokes.Space 2 → ℂ}
    (hg : ContDiff ℝ ∞ g) (hper : ClayNavierStokes.IsOnePeriodic g) (k : Freq) :
    fourierCoeff2D (partialDeriv 0 g) k = (2 * Real.pi * Complex.I * (k 0 : ℂ)) * fourierCoeff2D g k := by
  have hg' : Continuous (partialDeriv 0 g) := (partialDeriv_contDiff hg).continuous
  rw [fourierCoeff2D_eq_iterated_xy hg' k, fourierCoeff2D_eq_iterated_xy hg.continuous k,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun y _ => ?_
  have hibp := ibp_unit_interval (h := fun x => g (pt (x, y)))
    (h' := fun x => partialDeriv 0 g (pt (x, y)))
    (fun x => hasDerivAt_pt_fst hg x y)
    (hg'.comp (continuous_pt.comp (continuous_id.prodMk continuous_const)))
    (by
      have h1 : pt (1, y) = pt (0, y) + EuclideanSpace.single 0 1 := by
        simpa using pt_add_fst 0 y 1
      rw [h1, hper])
    (k 0)
  rw [hibp]
  ring

lemma fourierCoeff2D_partialDeriv_one {g : ClayNavierStokes.Space 2 → ℂ}
    (hg : ContDiff ℝ ∞ g) (hper : ClayNavierStokes.IsOnePeriodic g) (k : Freq) :
    fourierCoeff2D (partialDeriv 1 g) k = (2 * Real.pi * Complex.I * (k 1 : ℂ)) * fourierCoeff2D g k := by
  have hg' : Continuous (partialDeriv 1 g) := (partialDeriv_contDiff hg).continuous
  rw [fourierCoeff2D_eq_iterated_yx hg' k, fourierCoeff2D_eq_iterated_yx hg.continuous k,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ => ?_
  have hibp := ibp_unit_interval (h := fun y => g (pt (x, y)))
    (h' := fun y => partialDeriv 1 g (pt (x, y)))
    (fun y => hasDerivAt_pt_snd hg x y)
    (hg'.comp (continuous_pt.comp (continuous_const.prodMk continuous_id)))
    (by
      have h1 : pt (x, 1) = pt (x, 0) + EuclideanSpace.single 1 1 := by
        simpa using pt_add_snd x 0 1
      rw [h1, hper])
    (k 1)
  rw [hibp]
  ring

lemma fourierCoeff2D_iterated_partialDeriv_zero {g : ClayNavierStokes.Space 2 → ℂ}
    (hg : ContDiff ℝ ∞ g) (hper : ClayNavierStokes.IsOnePeriodic g) (p : ℕ) (k : Freq) :
    fourierCoeff2D ((partialDeriv 0)^[p] g) k =
      (2 * Real.pi * Complex.I * (k 0 : ℂ)) ^ p * fourierCoeff2D g k := by
  induction p with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',
      fourierCoeff2D_partialDeriv_zero (iterated_partialDeriv_contDiff hg n)
        (iterated_partialDeriv_isOnePeriodic hper n) k, ih]
    ring

lemma fourierCoeff2D_iterated_partialDeriv_one {g : ClayNavierStokes.Space 2 → ℂ}
    (hg : ContDiff ℝ ∞ g) (hper : ClayNavierStokes.IsOnePeriodic g) (p : ℕ) (k : Freq) :
    fourierCoeff2D ((partialDeriv 1)^[p] g) k =
      (2 * Real.pi * Complex.I * (k 1 : ℂ)) ^ p * fourierCoeff2D g k := by
  induction p with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',
      fourierCoeff2D_partialDeriv_one (iterated_partialDeriv_contDiff hg n)
        (iterated_partialDeriv_isOnePeriodic hper n) k, ih]
    ring

/-! ## Rapid decay of Fourier coefficients -/

lemma norm_fourierCoeff2D_bounded {g : ClayNavierStokes.Space 2 → ℂ} (hg : Continuous g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : Freq, ‖fourierCoeff2D g k‖ ≤ C := by
  have hcomp : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hne : (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1).Nonempty := ⟨(0, 0), by simp⟩
  have hcont : Continuous (fun z : ℝ × ℝ => ‖g (pt z)‖) := hg.norm.comp continuous_pt
  obtain ⟨z₀, _, hz₀⟩ := hcomp.exists_isMaxOn hne hcont.continuousOn
  let C : ℝ := ‖g (pt z₀)‖
  refine ⟨C, norm_nonneg _, fun k => ?_⟩
  unfold fourierCoeff2D
  have hmeas_univ : (unitMeasIoc.prod unitMeasIoc) Set.univ = 1 := by
    rw [← Set.univ_prod_univ, Measure.prod_prod, unitMeasIoc_univ, mul_one]
  have hbound : ∀ᵐ z ∂(unitMeasIoc.prod unitMeasIoc),
      ‖Complex.exp (-2 * Real.pi * Complex.I * ((k 0 : ℂ) * (z.1 : ℂ) + (k 1 : ℂ) * (z.2 : ℂ))) * g (pt z)‖ ≤ C := by
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with z hz
    rw [norm_mul]
    have hexp_norm :
        ‖Complex.exp (-2 * Real.pi * Complex.I * ((k 0 : ℂ) * (z.1 : ℂ) + (k 1 : ℂ) * (z.2 : ℂ)))‖ = 1 := by
      have harg : -2 * Real.pi * Complex.I * ((k 0 : ℂ) * (z.1 : ℂ) + (k 1 : ℂ) * (z.2 : ℂ)) =
          (((-2 * Real.pi * ((k 0 : ℝ) * z.1 + (k 1 : ℝ) * z.2) : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [hexp_norm, one_mul]
    exact hz₀ ⟨Ioc_subset_Icc_self hz.1, Ioc_subset_Icc_self hz.2⟩
  have hle := MeasureTheory.norm_integral_le_of_norm_le_const hbound
  have hreal : (unitMeasIoc.prod unitMeasIoc).real Set.univ = 1 := by
    rw [Measure.real_def, hmeas_univ, ENNReal.toReal_one]
  simpa [hreal] using hle

lemma sobolevWeight_pow_le (m : ℕ) (k : Freq) :
    sobolevWeight k ^ m ≤ 3 ^ m * (1 + (k 0 : ℝ) ^ (2 * m) + (k 1 : ℝ) ^ (2 * m)) := by
  have h1 : 0 ≤ (k 0 : ℝ) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (k 1 : ℝ) ^ 2 := sq_nonneg _
  have hmax : sobolevWeight k ≤ 3 * max (1 : ℝ) (max ((k 0 : ℝ) ^ 2) ((k 1 : ℝ) ^ 2)) := by
    unfold sobolevWeight freqNormSq
    have ha : (1 : ℝ) ≤ max (1 : ℝ) (max ((k 0 : ℝ) ^ 2) ((k 1 : ℝ) ^ 2)) := le_max_left _ _
    have hb : (k 0 : ℝ) ^ 2 ≤ max (1 : ℝ) (max ((k 0 : ℝ) ^ 2) ((k 1 : ℝ) ^ 2)) :=
      (le_max_left _ _).trans (le_max_right _ _)
    have hc : (k 1 : ℝ) ^ 2 ≤ max (1 : ℝ) (max ((k 0 : ℝ) ^ 2) ((k 1 : ℝ) ^ 2)) :=
      (le_max_right _ _).trans (le_max_right _ _)
    linarith
  have hpow : sobolevWeight k ^ m ≤
      (3 * max (1 : ℝ) (max ((k 0 : ℝ) ^ 2) ((k 1 : ℝ) ^ 2))) ^ m :=
    pow_le_pow_left₀ (by unfold sobolevWeight freqNormSq; positivity) hmax m
  rw [mul_pow] at hpow
  have hmp : max (1 : ℝ) (max ((k 0 : ℝ) ^ 2) ((k 1 : ℝ) ^ 2)) ^ m ≤
      1 + (k 0 : ℝ) ^ (2 * m) + (k 1 : ℝ) ^ (2 * m) := by
    have h0' : 0 ≤ (k 0 : ℝ) ^ (2 * m) := by rw [pow_mul]; positivity
    have h1' : 0 ≤ (k 1 : ℝ) ^ (2 * m) := by rw [pow_mul]; positivity
    rcases le_total (1 : ℝ) (max ((k 0 : ℝ) ^ 2) ((k 1 : ℝ) ^ 2)) with hM | hM
    · rw [max_eq_right hM]
      rcases le_total ((k 0 : ℝ) ^ 2) ((k 1 : ℝ) ^ 2) with h01 | h01
      · rw [max_eq_right h01, ← pow_mul]; linarith
      · rw [max_eq_left h01, ← pow_mul]; linarith
    · rw [max_eq_left hM, one_pow]; linarith
  exact hpow.trans (mul_le_mul_of_nonneg_left hmp (by positivity))

lemma fourierCoeff2D_decay_bound {g : ClayNavierStokes.Space 2 → ℂ}
    (hg : ContDiff ℝ ∞ g) (hper : ClayNavierStokes.IsOnePeriodic g) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : Freq, sobolevWeight k ^ p * ‖fourierCoeff2D g k‖ ≤ C := by
  obtain ⟨C0, hC0, hb0⟩ := norm_fourierCoeff2D_bounded hg.continuous
  obtain ⟨Cx, hCx, hbx⟩ := norm_fourierCoeff2D_bounded (iterated_partialDeriv_contDiff (j := 0) hg (2 * p)).continuous
  obtain ⟨Cy, hCy, hby⟩ := norm_fourierCoeff2D_bounded (iterated_partialDeriv_contDiff (j := 1) hg (2 * p)).continuous
  refine ⟨3 ^ p * (C0 + Cx + Cy), by positivity, fun k => ?_⟩
  have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hkx : (k 0 : ℝ) ^ (2 * p) * ‖fourierCoeff2D g k‖ ≤ Cx := by
    have heq := fourierCoeff2D_iterated_partialDeriv_zero hg hper (2 * p) k
    have hnorm := hbx k
    rw [heq, norm_mul, norm_pow] at hnorm
    have hfac : ‖2 * (Real.pi : ℂ) * Complex.I * (k 0 : ℂ)‖ = (2 * Real.pi) * |(k 0 : ℝ)| := by
      simp [abs_of_pos Real.pi_pos]
    rw [hfac, mul_pow] at hnorm
    have hpow_ge : (1 : ℝ) ≤ (2 * Real.pi) ^ (2 * p) := one_le_pow₀ hpi
    have habs_eq : |(k 0 : ℝ)| ^ (2 * p) = (k 0 : ℝ) ^ (2 * p) := by
      rw [pow_mul, sq_abs, ← pow_mul]
    rw [habs_eq] at hnorm
    have hnn : 0 ≤ (k 0 : ℝ) ^ (2 * p) * ‖fourierCoeff2D g k‖ := by
      rw [pow_mul]; positivity
    nlinarith
  have hky : (k 1 : ℝ) ^ (2 * p) * ‖fourierCoeff2D g k‖ ≤ Cy := by
    have heq := fourierCoeff2D_iterated_partialDeriv_one hg hper (2 * p) k
    have hnorm := hby k
    rw [heq, norm_mul, norm_pow] at hnorm
    have hfac : ‖2 * (Real.pi : ℂ) * Complex.I * (k 1 : ℂ)‖ = (2 * Real.pi) * |(k 1 : ℝ)| := by
      simp [abs_of_pos Real.pi_pos]
    rw [hfac, mul_pow] at hnorm
    have hpow_ge : (1 : ℝ) ≤ (2 * Real.pi) ^ (2 * p) := one_le_pow₀ hpi
    have habs_eq : |(k 1 : ℝ)| ^ (2 * p) = (k 1 : ℝ) ^ (2 * p) := by
      rw [pow_mul, sq_abs, ← pow_mul]
    rw [habs_eq] at hnorm
    have hnn : 0 ≤ (k 1 : ℝ) ^ (2 * p) * ‖fourierCoeff2D g k‖ := by
      rw [pow_mul]; positivity
    nlinarith
  have h1 : 1 * ‖fourierCoeff2D g k‖ ≤ C0 := by simpa using hb0 k
  have hsum := sobolevWeight_pow_le p k
  calc sobolevWeight k ^ p * ‖fourierCoeff2D g k‖
      ≤ 3 ^ p * (1 + (k 0 : ℝ) ^ (2 * p) + (k 1 : ℝ) ^ (2 * p)) * ‖fourierCoeff2D g k‖ :=
        mul_le_mul_of_nonneg_right hsum (norm_nonneg _)
    _ = 3 ^ p * (1 * ‖fourierCoeff2D g k‖ + (k 0 : ℝ) ^ (2 * p) * ‖fourierCoeff2D g k‖ +
          (k 1 : ℝ) ^ (2 * p) * ‖fourierCoeff2D g k‖) := by ring
    _ ≤ 3 ^ p * (C0 + Cx + Cy) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith

lemma fourierCoeff2D_summable {g : ClayNavierStokes.Space 2 → ℂ}
    (hg : ContDiff ℝ ∞ g) (hper : ClayNavierStokes.IsOnePeriodic g) :
    Summable (fourierCoeff2D g) := by
  obtain ⟨C, hC, hb⟩ := fourierCoeff2D_decay_bound hg hper 2
  refine Summable.of_norm_bounded (g := fun k : Freq => C * sobolevWeight k ^ (-2 : ℝ))
    (summable_sobolevWeight_neg_two.mul_left C) (fun k => ?_)
  have hw : 0 < sobolevWeight k := by unfold sobolevWeight freqNormSq; positivity
  have hw2 : 0 < sobolevWeight k ^ (2 : ℕ) := pow_pos hw 2
  have hneg : sobolevWeight k ^ (-2 : ℝ) = (sobolevWeight k ^ (2 : ℕ))⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hw.le, Real.rpow_natCast]
  rw [hneg, ← div_eq_mul_inv, le_div_iff₀ hw2, mul_comm]
  exact hb k

lemma fourierCoeff2D_summable_weighted_sq {g : ClayNavierStokes.Space 2 → ℂ}
    (hg : ContDiff ℝ ∞ g) (hper : ClayNavierStokes.IsOnePeriodic g) (m : ℕ) :
    Summable fun k : Freq => sobolevWeight k ^ (m : ℝ) * ‖fourierCoeff2D g k‖ ^ 2 := by
  obtain ⟨C, hC, hb⟩ := fourierCoeff2D_decay_bound hg hper (m + 1)
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (Real.rpow_nonneg (by unfold sobolevWeight freqNormSq; positivity) _) (sq_nonneg _))
    (fun k => ?_) (summable_sobolevWeight_neg_two.mul_left (C ^ 2))
  have hw : 1 ≤ sobolevWeight k := by unfold sobolevWeight freqNormSq; linarith [sq_nonneg (k 0 : ℝ), sq_nonneg (k 1 : ℝ)]
  have hwpos : 0 < sobolevWeight k := by linarith
  have hsq : sobolevWeight k ^ (2 * m + 2) * ‖fourierCoeff2D g k‖ ^ 2 ≤ C ^ 2 := by
    have h1 : (sobolevWeight k ^ (m + 1) * ‖fourierCoeff2D g k‖) ^ 2 ≤ C ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (pow_nonneg hwpos.le _) (norm_nonneg _)) (hb k) 2
    rw [mul_pow, ← pow_mul] at h1
    have hexp : (m + 1) * 2 = 2 * m + 2 := by omega
    rwa [hexp] at h1
  have hneg : sobolevWeight k ^ (-2 : ℝ) = (sobolevWeight k ^ (2 : ℕ))⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hwpos.le, Real.rpow_natCast]
  rw [hneg, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hwpos 2), Real.rpow_natCast]
  have hpow_le : sobolevWeight k ^ m * sobolevWeight k ^ 2 ≤ sobolevWeight k ^ (2 * m + 2) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hw (by omega)
  calc sobolevWeight k ^ m * ‖fourierCoeff2D g k‖ ^ 2 * sobolevWeight k ^ 2
      = (sobolevWeight k ^ m * sobolevWeight k ^ 2) * ‖fourierCoeff2D g k‖ ^ 2 := by ring
    _ ≤ sobolevWeight k ^ (2 * m + 2) * ‖fourierCoeff2D g k‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hpow_le (sq_nonneg _)
    _ ≤ C ^ 2 := hsq

/-! ## Reality & Divergence-free on Fourier coefficients -/

lemma fourierCoeff2D_real {f : ClayNavierStokes.Space 2 → ℝ} (k : Freq) :
    fourierCoeff2D (fun x => (f x : ℂ)) (-k) = star (fourierCoeff2D (fun x => (f x : ℂ)) k) := by
  unfold fourierCoeff2D
  rw [Complex.star_def, ← integral_conj]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2
  simp only [Pi.neg_apply, Int.cast_neg, map_mul, map_add, map_neg, map_ofNat,
    Complex.conj_ofReal, Complex.conj_I, map_intCast]
  ring

lemma divergence_eq_sum_partialDeriv {u₀ : ClayNavierStokes.Space 2 → ClayNavierStokes.Space 2}
    (hu₀ : ContDiff ℝ ∞ u₀) (x : ClayNavierStokes.Space 2) :
    (ClayNavierStokes.divergence u₀ x : ℂ) =
      partialDeriv 0 (fun y => (u₀ y 0 : ℂ)) x + partialDeriv 1 (fun y => (u₀ y 1 : ℂ)) x := by
  have htr : ClayNavierStokes.divergence u₀ x =
      (fderiv ℝ u₀ x (EuclideanSpace.single 0 1)) 0 +
      (fderiv ℝ u₀ x (EuclideanSpace.single 1 1)) 1 := by
    unfold ClayNavierStokes.divergence
    let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace, Fin.sum_univ_two]
    simp [b, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]
  rw [htr, Complex.ofReal_add]
  congr 1
  · unfold partialDeriv
    have hproj : HasFDerivAt (fun y : ClayNavierStokes.Space 2 => (u₀ y 0 : ℂ))
        ((Complex.ofRealCLM.comp (EuclideanSpace.proj (0 : Fin 2))).comp (fderiv ℝ u₀ x)) x :=
      ((Complex.ofRealCLM.comp (EuclideanSpace.proj (0 : Fin 2))).hasFDerivAt).comp x
        ((hu₀.differentiable (by simp) x).hasFDerivAt)
    rw [hproj.fderiv]
    simp
  · unfold partialDeriv
    have hproj : HasFDerivAt (fun y : ClayNavierStokes.Space 2 => (u₀ y 1 : ℂ))
        ((Complex.ofRealCLM.comp (EuclideanSpace.proj (1 : Fin 2))).comp (fderiv ℝ u₀ x)) x :=
      ((Complex.ofRealCLM.comp (EuclideanSpace.proj (1 : Fin 2))).hasFDerivAt).comp x
        ((hu₀.differentiable (by simp) x).hasFDerivAt)
    rw [hproj.fderiv]
    simp

/-! ## Descent to `UnitAddTorus (Fin 2)` and pointwise Fourier inversion -/

/-- Lift a 1-periodic function `Space 2 → ℂ` to `UnitAddTorus (Fin 2)`. -/
noncomputable def liftTorus (g : ClayNavierStokes.Space 2 → ℂ) (z : UnitAddTorus (Fin 2)) : ℂ :=
  g (pt (Quotient.out (z 0), Quotient.out (z 1)))

lemma liftTorus_mk {g : ClayNavierStokes.Space 2 → ℂ} (hper : ClayNavierStokes.IsOnePeriodic g)
    (x : Fin 2 → ℝ) :
    liftTorus g (fun i => (x i : AddCircle (1 : ℝ))) = g (pt (x 0, x 1)) := by
  unfold liftTorus
  have hrel : ∀ i : Fin 2, ∃ m : ℤ, Quotient.out ((x i : AddCircle (1 : ℝ))) = x i + (m : ℝ) := by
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
  rw [hm0, hm1]
  have hpt : pt (x 0 + (m0 : ℝ), x 1 + (m1 : ℝ)) =
      pt (x 0, x 1) + (m0 : ℝ) • EuclideanSpace.single 0 1 + (m1 : ℝ) • EuclideanSpace.single 1 1 := by
    ext i; fin_cases i <;> simp [pt]
  rw [hpt]
  exact isOnePeriodic_add_freq hper (pt (x 0, x 1)) ![m0, m1]

lemma continuous_liftTorus {g : ClayNavierStokes.Space 2 → ℂ} (hg : Continuous g)
    (hper : ClayNavierStokes.IsOnePeriodic g) : Continuous (liftTorus g) := by
  let q : (Fin 2 → ℝ) → UnitAddTorus (Fin 2) := fun x i => (x i : AddCircle (1 : ℝ))
  have hq_open : IsOpenMap q := by
    let e₁ : (Fin 2 → ℝ) ≃ₜ ℝ × ℝ :=
      { toFun := fun x => (x 0, x 1)
        invFun := fun p => ![p.1, p.2]
        left_inv := fun x => by ext i; fin_cases i <;> rfl
        right_inv := fun ⟨_, _⟩ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by
          refine continuous_pi fun i => ?_
          fin_cases i <;> [exact continuous_fst; exact continuous_snd] }
    let e₂ : UnitAddTorus (Fin 2) ≃ₜ AddCircle (1 : ℝ) × AddCircle (1 : ℝ) :=
      { toFun := fun z => (z 0, z 1)
        invFun := fun p => ![p.1, p.2]
        left_inv := fun z => by ext i; fin_cases i <;> rfl
        right_inv := fun ⟨_, _⟩ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by
          refine continuous_pi fun i => ?_
          fin_cases i <;> [exact continuous_fst; exact continuous_snd] }
    have hcomp : q = e₂.symm ∘ Prod.map (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ))
        (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) ∘ e₁ := by
      funext x; ext i; fin_cases i <;> rfl
    rw [hcomp]
    exact e₂.symm.isOpenMap.comp
      ((QuotientAddGroup.isOpenMap_coe.prodMap QuotientAddGroup.isOpenMap_coe).comp e₁.isOpenMap)
  have hq_surj : Function.Surjective q := fun z =>
    ⟨fun i => Quotient.out (z i), funext fun i => Quotient.out_eq (z i)⟩
  have hq_quot : Topology.IsQuotientMap q :=
    hq_open.isQuotientMap (continuous_pi fun i =>
      (QuotientAddGroup.continuous_mk).comp (continuous_apply i)) hq_surj
  rw [hq_quot.continuous_iff]
  have hcomp : liftTorus g ∘ q = fun x : Fin 2 → ℝ => g (pt (x 0, x 1)) :=
    funext fun x => liftTorus_mk hper x
  rw [hcomp]
  have hpt := continuous_pt
  fun_prop

lemma mFourier_apply_coe (k : Freq) (x : Fin 2 → ℝ) :
    UnitAddTorus.mFourier k (fun i => (x i : AddCircle (1 : ℝ))) =
      Complex.exp (2 * Real.pi * Complex.I * ((k 0 : ℂ) * (x 0 : ℂ) + (k 1 : ℂ) * (x 1 : ℂ))) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two,
    AddCircle.fourier_coe_apply, Complex.ofReal_one, div_one, ← Complex.exp_add]
  congr 1
  ring

lemma mFourierCoeff_liftTorus_eq {g : ClayNavierStokes.Space 2 → ℂ}
    (hper : ClayNavierStokes.IsOnePeriodic g) (k : Freq) :
    UnitAddTorus.mFourierCoeff (liftTorus g) k = fourierCoeff2D g k := by
  rw [UnitAddTorus.mFourierCoeff_eq_integral _ k (fun _ => (0 : ℝ))]
  simp only [zero_add, smul_eq_mul]
  let e : ℝ × ℝ ≃ᵐ (Fin 2 → ℝ) := MeasurableEquiv.finTwoArrow.symm
  have he : MeasurePreserving e volume volume := (volume_preserving_finTwoArrow ℝ).symm
  rw [← he.setIntegral_preimage_emb e.measurableEmbedding]
  have hpre : e ⁻¹' {x : Fin 2 → ℝ | ∀ i, x i ∈ Ioc (0 : ℝ) 1} = Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1 := by
    ext z
    simp only [mem_preimage, mem_ofPred_eq, Fin.forall_fin_two, mem_prod, e, MeasurableEquiv.finTwoArrow]
    rfl
  rw [hpre]
  unfold fourierCoeff2D
  rw [Measure.prod_restrict]
  refine setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioc) fun z _ => ?_
  rw [mFourier_apply_coe, liftTorus_mk hper]
  have he0 : e z 0 = z.1 := rfl
  have he1 : e z 1 = z.2 := rfl
  rw [he0, he1]
  simp only [Pi.neg_apply, Int.cast_neg]
  congr 2
  ring

lemma hasSum_fourier_of_smooth_periodic {g : ClayNavierStokes.Space 2 → ℂ}
    (hg : ContDiff ℝ ∞ g) (hper : ClayNavierStokes.IsOnePeriodic g) (x : ClayNavierStokes.Space 2) :
    HasSum (fun k : Freq => fourierCoeff2D g k *
      Complex.exp (2 * Real.pi * Complex.I * ((k 0 : ℂ) * (x 0 : ℂ) + (k 1 : ℂ) * (x 1 : ℂ)))) (g x) := by
  let G : C(UnitAddTorus (Fin 2), ℂ) := ⟨liftTorus g, continuous_liftTorus hg.continuous hper⟩
  have hcoeff : UnitAddTorus.mFourierCoeff G = fourierCoeff2D g :=
    funext fun k => mFourierCoeff_liftTorus_eq hper k
  have hsum_coeff : Summable (UnitAddTorus.mFourierCoeff G) := by
    rw [hcoeff]; exact fourierCoeff2D_summable hg hper
  have hpoint := UnitAddTorus.hasSum_mFourier_series_apply_of_summable hsum_coeff
    (fun i : Fin 2 => (x i : AddCircle (1 : ℝ)))
  have hval : G (fun i : Fin 2 => (x i : AddCircle (1 : ℝ))) = g x := by
    change liftTorus g (fun i => (x i : AddCircle (1 : ℝ))) = g x
    rw [liftTorus_mk hper]
    congr 1
    ext i; fin_cases i <;> simp [pt]
  rw [hval] at hpoint
  refine hpoint.congr_fun fun k => ?_
  simp only [smul_eq_mul, hcoeff, mFourier_apply_coe]

end FourierBridge

open FourierBridge

/-- **L11a:** Smooth 1-periodic divergence-free initial data yield rapidly decaying real divergence-free modes
whose Fourier series reproduces `u₀`. -/
theorem initial_data_to_modes {u₀ : ClayNavierStokes.Space 2 → ClayNavierStokes.Space 2}
    (hu₀ : ClayNavierStokes.InitialVelocityConditionPeriodic u₀) :
    ∃ m₀ : Mode2, RapidDecay m₀ ∧ IsRealMode m₀ ∧ IsDivFreeMode m₀ ∧
      ∀ x, evalMode m₀ x = u₀ x := by
  let g : Fin 2 → ClayNavierStokes.Space 2 → ℂ := fun i x => (u₀ x i : ℂ)
  have hg_smooth : ∀ i : Fin 2, ContDiff ℝ ∞ (g i) := fun i =>
    Complex.ofRealCLM.contDiff.comp ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hu₀.smooth)
  have hg_per : ∀ i : Fin 2, ClayNavierStokes.IsOnePeriodic (g i) := fun i x j => by
    simp [g, hu₀.isOnePeriodic x j]
  let m₀ : Mode2 := fun k i => fourierCoeff2D (g i) k
  refine ⟨m₀, ?_, ?_, ?_, ?_⟩
  · -- RapidDecay m₀
    intro m
    unfold MemH vecNormSq
    have h0 := fourierCoeff2D_summable_weighted_sq (hg_smooth 0) (hg_per 0) m
    have h1 := fourierCoeff2D_summable_weighted_sq (hg_smooth 1) (hg_per 1) m
    simpa [mul_add, m₀] using h0.add h1
  · -- IsRealMode m₀
    intro k i
    exact fourierCoeff2D_real k
  · -- IsDivFreeMode m₀
    intro k
    have hdiv0 : ∀ x, partialDeriv 0 (g 0) x + partialDeriv 1 (g 1) x = 0 := by
      intro x
      rw [← divergence_eq_sum_partialDeriv hu₀.smooth x, hu₀.div_free x, Complex.ofReal_zero]
    have hzero : fourierCoeff2D (fun x => partialDeriv 0 (g 0) x + partialDeriv 1 (g 1) x) k = 0 := by
      simp [fourierCoeff2D, hdiv0]
    have hadd : fourierCoeff2D (fun x => partialDeriv 0 (g 0) x + partialDeriv 1 (g 1) x) k =
        fourierCoeff2D (partialDeriv 0 (g 0)) k + fourierCoeff2D (partialDeriv 1 (g 1)) k := by
      unfold fourierCoeff2D
      have h1 : Integrable (fun z : ℝ × ℝ =>
          Complex.exp (-2 * Real.pi * Complex.I * ((k 0 : ℂ) * (z.1 : ℂ) + (k 1 : ℂ) * (z.2 : ℂ))) *
            partialDeriv 0 (g 0) (pt z)) (unitMeasIoc.prod unitMeasIoc) :=
        integrable_square_Ioc (by
          have hpt := continuous_pt
          have hc := (partialDeriv_contDiff (j := 0) (hg_smooth 0)).continuous
          fun_prop)
      have h2 : Integrable (fun z : ℝ × ℝ =>
          Complex.exp (-2 * Real.pi * Complex.I * ((k 0 : ℂ) * (z.1 : ℂ) + (k 1 : ℂ) * (z.2 : ℂ))) *
            partialDeriv 1 (g 1) (pt z)) (unitMeasIoc.prod unitMeasIoc) :=
        integrable_square_Ioc (by
          have hpt := continuous_pt
          have hc := (partialDeriv_contDiff (j := 1) (hg_smooth 1)).continuous
          fun_prop)
      simpa only [mul_add] using integral_add h1 h2
    rw [hadd, fourierCoeff2D_partialDeriv_zero (hg_smooth 0) (hg_per 0) k,
      fourierCoeff2D_partialDeriv_one (hg_smooth 1) (hg_per 1) k] at hzero
    have hfac : (2 * (Real.pi : ℂ) * Complex.I) * ((k 0 : ℂ) * m₀ k 0 + (k 1 : ℂ) * m₀ k 1) = 0 := by
      dsimp only [m₀]
      linear_combination hzero
    have hne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
    exact (mul_eq_zero.mp hfac).resolve_left hne
  · -- ∀ x, evalMode m₀ x = u₀ x
    intro x
    ext i
    change (∑' k : Freq, fourierCoeff2D (g i) k *
      Complex.exp (2 * Real.pi * Complex.I * ((k 0 : ℂ) * (x 0 : ℂ) + (k 1 : ℂ) * (x 1 : ℂ)))).re = u₀ x i
    have hsum := hasSum_fourier_of_smooth_periodic (hg_smooth i) (hg_per i) x
    rw [hsum.tsum_eq]
    simp [g]

end LeanBoard.NS2D
