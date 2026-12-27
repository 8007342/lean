import LeanBoard.Proofs.EnergyCancellation
import LeanBoard.Proofs.Ladyzhenskaya
import LeanBoard.Proofs.LiouvilleSpace
import LeanBoard.Proofs.LoomisWhitney
import LeanBoard.Proofs.SmoothExtension
import LeanBoard.Proofs.SobolevSix
import LeanBoard.Proofs.SquareBlowup

/-!
# The conditions of the statements on functions can be met

One small example for each statement with conditions, not the zero function where that is possible. The table is in
`research/lean/vacuity.md`.
-/

open MeasureTheory Set Filter Topology ContDiff
open scoped Laplacian ENNReal

namespace LeanBoard.Vacuity

open NavierStokes (Space)

/-! ### A smooth field with compact support that is not 0 -/

/-- 1 near the origin and 0 far away. -/
noncomputable def chi (n : ℕ) : ContDiffBump (0 : Space n) := ⟨1, 2, one_pos, one_lt_two⟩

/-- Near the origin it points along the first axis; far away it is 0. -/
noncomputable def blob (n : ℕ) (x : Space (n + 1)) : Space (n + 1) := chi (n + 1) x • EuclideanSpace.single 0 1

theorem blob_contDiff (n : ℕ) : ContDiff ℝ 1 (blob n) := (chi (n + 1)).contDiff.smul contDiff_const

theorem blob_compact (n : ℕ) : HasCompactSupport (blob n) := (chi (n + 1)).hasCompactSupport.smul_right

theorem blob_zero (n : ℕ) : blob n 0 = EuclideanSpace.single 0 1 := by
  have : chi (n + 1) 0 = 1 := (chi (n + 1)).one_of_mem_closedBall (by simp [chi])
  simp [blob, this]

theorem blob_integral_pos (n m : ℕ) (hm : m ≠ 0) : 0 < ∫ x, ‖blob n x‖ ^ m := by
  refine Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := 0) ((blob_contDiff n).continuous.norm.pow m)
    ?_ (fun x => by positivity) (by simp [blob_zero])
  exact (blob_compact n).norm.comp_left (g := fun r : ℝ => r ^ m) (by simp [hm])

/-- In Ladyzhenskaya's inequality the constant must be positive: the conclusion is not true for a cheap reason. -/
theorem ladyzhenskaya_const_pos {C : ℝ} (h : ∀ u : Space 2 → Space 2, ContDiff ℝ 1 u → HasCompactSupport u →
    ∫ x, ‖u x‖ ^ 4 ≤ C * (∫ x, ‖u x‖ ^ 2) * ∫ x, ‖fderiv ℝ u x‖ ^ 2) : 0 < C := by
  by_contra hC
  have h1 := (blob_integral_pos 1 4 (by norm_num)).trans_le (h _ (blob_contDiff 1) (blob_compact 1))
  have h2 : 0 ≤ ∫ x, ‖blob 1 x‖ ^ 2 := integral_nonneg fun x => by positivity
  have h3 : 0 ≤ ∫ x, ‖fderiv ℝ (blob 1) x‖ ^ 2 := integral_nonneg fun x => by positivity
  exact absurd h1 (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hC) h2) h3))

example : ∃ C : ℝ, 0 < C ∧ ∫ x, ‖blob 1 x‖ ^ 4 ≤ C * (∫ x, ‖blob 1 x‖ ^ 2) * ∫ x, ‖fderiv ℝ (blob 1) x‖ ^ 2 := by
  obtain ⟨C, h⟩ := NavierStokes.ladyzhenskaya
  exact ⟨C, ladyzhenskaya_const_pos h, h _ (blob_contDiff 1) (blob_compact 1)⟩

/-- The same for Sobolev's inequality. -/
theorem sobolev_const_pos {C : ℝ} (h : ∀ u : Space 3 → Space 3, ContDiff ℝ 1 u → HasCompactSupport u →
    ∫ x, ‖u x‖ ^ 6 ≤ C * (∫ x, ‖fderiv ℝ u x‖ ^ 2) ^ 3) : 0 < C := by
  by_contra hC
  have h1 := (blob_integral_pos 2 6 (by norm_num)).trans_le (h _ (blob_contDiff 2) (blob_compact 2))
  have h3 : 0 ≤ ∫ x, ‖fderiv ℝ (blob 2) x‖ ^ 2 := integral_nonneg fun x => by positivity
  exact absurd h1 (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hC) (pow_nonneg h3 3)))

example : ∃ C : ℝ, 0 < C ∧ ∫ x, ‖blob 2 x‖ ^ 6 ≤ C * (∫ x, ‖fderiv ℝ (blob 2) x‖ ^ 2) ^ 3 := by
  obtain ⟨C, h⟩ := NavierStokes.sobolev_six
  exact ⟨C, sobolev_const_pos h, h _ (blob_contDiff 2) (blob_compact 2)⟩

/-! ### The energy cancellation: a wind along the first axis that changes with the height, and the field above

The function under the integral is not 0 everywhere, so the integral is 0 because gain and loss cancel. -/

noncomputable def wind (x : Space 2) : Space 2 := (1 + x 1 ^ 2) • EuclideanSpace.single 0 1

theorem wind_hasFDerivAt (x : Space 2) : HasFDerivAt wind
    (((2 * x 1) • (EuclideanSpace.proj 1 : Space 2 →L[ℝ] ℝ)).smulRight (EuclideanSpace.single 0 1 : Space 2)) x := by
  have h1 : HasFDerivAt (fun x : Space 2 => x 1) (EuclideanSpace.proj 1 : Space 2 →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj 1 : Space 2 →L[ℝ] ℝ).hasFDerivAt
  have h2 := ((h1.pow 2).const_add 1).smul_const (EuclideanSpace.single 0 1 : Space 2)
  refine h2.congr_fderiv ?_
  ext v i
  simp

theorem wind_div (x : Space 2) : NavierStokes.divergence wind x = 0 := by
  simp [NavierStokes.divergence, (wind_hasFDerivAt x).fderiv, Fin.sum_univ_two]

example : ∫ x, inner ℝ (fderiv ℝ (blob 1) x (wind x)) (blob 1 x) = 0 :=
  NavierStokes.energy_cancellation wind (blob 1) (by unfold wind; fun_prop) wind_div (blob_contDiff 1) (blob_compact 1)

theorem work_not_zero : ∃ x, inner ℝ (fderiv ℝ (blob 1) x (wind x)) (blob 1 x) ≠ 0 := by
  by_contra! h
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => ‖blob 1 (s • EuclideanSpace.single 0 1)‖ ^ 2) 0 s := by
    intro s
    have hl : HasDerivAt (fun s : ℝ => s • (EuclideanSpace.single 0 1 : Space 2)) (EuclideanSpace.single 0 1) s := by
      simpa using (hasDerivAt_id s).smul_const (EuclideanSpace.single 0 1 : Space 2)
    have hb := ((blob_contDiff 1).differentiable (by simp) (s • EuclideanSpace.single 0 1)).hasFDerivAt
    refine (hb.comp_hasDerivAt s hl).norm_sq.congr_deriv ?_
    have h1 := h (s • EuclideanSpace.single 0 1)
    have e : wind (s • EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 := by simp [wind]
    rw [e] at h1
    rw [real_inner_comm]
    simpa using h1
  have hc := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) 0 3
  have h3 : blob 1 ((3 : ℝ) • EuclideanSpace.single 0 1) = 0 := by
    have : chi 2 ((3 : ℝ) • EuclideanSpace.single 0 1) = 0 := by
      refine (chi 2).zero_of_le_dist ?_
      simp [chi, norm_smul]
      norm_num
    simp [blob, this]
  simp only [zero_smul, blob_zero, h3] at hc
  simp at hc

/-! ### Liouville: by the theorem itself only constants meet all conditions

So a trivial example is the only kind there is. The first coordinate shows what happens without the bound: it is smooth
and harmonic, and not constant. -/

example : ContDiff ℝ ∞ (fun _ : EuclideanSpace ℝ (Fin 3) => (5 : ℝ)) ∧
    (∀ x, Δ (fun _ : EuclideanSpace ℝ (Fin 3) => (5 : ℝ)) x = 0) ∧
    ∃ M, ∀ x : EuclideanSpace ℝ (Fin 3), |(fun _ => (5 : ℝ)) x| ≤ M :=
  ⟨contDiff_const, fun x => by simp, 5, fun x => by simp⟩

theorem harmonic_not_const : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 3) => x 0) ∧
    (∀ x, Δ (fun x : EuclideanSpace ℝ (Fin 3) => x 0) x = 0) ∧
    (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) 0 ≠ (0 : EuclideanSpace ℝ (Fin 3)) 0 := by
  refine ⟨by fun_prop, fun x => ?_, by simp⟩
  have e : fderiv ℝ (fun x : EuclideanSpace ℝ (Fin 3) => x 0) =
      fun _ => (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) :=
    funext fun x => (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.fderiv
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simp [iteratedFDeriv_two_apply, e]

/-! ### Loomis–Whitney: the unit cube, where both sides are 1 -/

/-- 1 on `[0, 1]`, and 0 elsewhere. -/
noncomputable def unitInd : ℝ → ℝ≥0∞ := (Icc (0 : ℝ) 1).indicator 1

theorem unitInd_meas : Measurable unitInd := measurable_one.indicator measurableSet_Icc

theorem unitInd_int : ∫⁻ x, unitInd x = 1 := by
  rw [unitInd, lintegral_indicator_one measurableSet_Icc]; simp

theorem unitInd_sq (x : ℝ) : unitInd x * unitInd x = unitInd x := by
  by_cases h : x ∈ Icc (0 : ℝ) 1 <;> simp [unitInd, h]

theorem square_int : ∫⁻ x, ∫⁻ y, (unitInd x * unitInd y) ^ 2 = 1 := by
  simp only [mul_pow, sq (unitInd _), unitInd_sq]
  simp [lintegral_const_mul _ unitInd_meas, unitInd_int]

theorem cube_int : ∫⁻ x, ∫⁻ y, ∫⁻ z, unitInd x * unitInd y * (unitInd y * unitInd z) * (unitInd x * unitInd z) = 1 := by
  have e : ∀ x y z, unitInd x * unitInd y * (unitInd y * unitInd z) * (unitInd x * unitInd z) =
      unitInd x * (unitInd y * unitInd z) := fun x y z => by
    calc _ = (unitInd x * unitInd x) * ((unitInd y * unitInd y) * (unitInd z * unitInd z)) := by ring
      _ = _ := by simp only [unitInd_sq]
  simp only [e]
  simp [lintegral_const_mul _ unitInd_meas, lintegral_const_mul _ (unitInd_meas.const_mul _), unitInd_int]

theorem unitSquare_meas : Measurable (Function.uncurry fun x y : ℝ => unitInd x * unitInd y) :=
  (unitInd_meas.comp measurable_fst).mul (unitInd_meas.comp measurable_snd)

/-- The theorem applied to the cube says `1 ^ 2 ≤ 1 * 1 * 1`, so no smaller constant would do. -/
example : (1 : ℝ≥0∞) ^ 2 ≤ 1 * 1 * 1 := by
  have h := LoomisWhitney.loomis_whitney unitSquare_meas unitSquare_meas unitSquare_meas
  rwa [cube_int, square_int] at h

/-! ### The smooth extension: `eˣ` before 0, and 0 from there on. This function itself jumps at 0. -/

noncomputable def cutExp (x : ℝ) : ℝ := if x < 0 then Real.exp x else 0

theorem cutExp_eqOn : EqOn cutExp Real.exp (Iio 0) := fun x hx => by simp [cutExp, mem_Iio.1 hx]

theorem cutExp_smooth : ContDiffOn ℝ ∞ cutExp (Iio 0) := Real.contDiff_exp.contDiffOn.congr cutExp_eqOn

theorem cutExp_limits (k : ℕ) : ∃ l, Tendsto (iteratedDeriv k cutExp) (𝓝[<] 0) (𝓝 l) := by
  refine ⟨Real.exp 0, ?_⟩
  refine ((Real.continuous_exp.tendsto 0).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have h : cutExp =ᶠ[𝓝 x] Real.exp := cutExp_eqOn.eventuallyEq_of_mem (Iio_mem_nhds hx)
  rw [h.iteratedDeriv_eq k, iteratedDeriv_eq_iterate, Real.iter_deriv_exp]

theorem cutExp_jumps : ¬ ContinuousAt cutExp 0 := by
  intro h
  have h1 : Tendsto cutExp (𝓝[<] 0) (𝓝 (cutExp 0)) := h.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto cutExp (𝓝[<] 0) (𝓝 (Real.exp 0)) :=
    ((Real.continuous_exp.tendsto 0).mono_left nhdsWithin_le_nhds).congr'
      (by filter_upwards [self_mem_nhdsWithin] with x hx using (cutExp_eqOn hx).symm)
  have := tendsto_nhds_unique h1 h2
  simp [cutExp] at this

example : ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ EqOn g cutExp (Iio 0) :=
  SmoothExtension.smooth_extension cutExp_smooth cutExp_limits

/-! ### The blow-up of `u' = u²`: the start `a = 2` has a solution up to the time `1/2`, so the first part is not empty,
and it reaches the largest time that the theorem allows -/

theorem blowup_example : ∃ u : ℝ → ℝ, u 0 = 2 ∧ u (1 / 4) = 4 ∧
    ∀ t ∈ Ico 0 (1 / 2 : ℝ), HasDerivWithinAt u (u t ^ 2) (Ico 0 (1 / 2)) t :=
  ⟨fun t => 2 / (1 - 2 * t), by norm_num, by norm_num, fun t ht =>
    ((NavierStokes.square_blowup 2 two_pos).2.1 t ht).hasDerivWithinAt⟩

end LeanBoard.Vacuity
