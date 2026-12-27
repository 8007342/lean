import Mathlib
import LeanBoard.Decay.Rest

/-!
# A test: an exact moving flow that comes to rest at exactly the rate of `comes_to_rest`

In every dimension, for two different directions `i` and `j`, every wind `c` and every viscosity `ν ≥ 0`,
`v(x, t) = c + e^(-4π²νt) sin (2π (x_j - c_j t)) e_i`
is a solution with pressure 0: layers that slide along `e_i`, carried by the wind and slowed by friction. Its mean is
`c`, and `∫ ‖v(t) - c‖² = e^(-8π²νt) / 2`. So the theorem holds with equality, and no greater rate than `8 π²` works
(`rate_sharp`), in dimension 2 and 3 alike.
-/

open MeasureTheory Set InnerProductSpace ClayNavierStokes LeanBoard.NS3D
open scoped ContDiff Laplacian

namespace LeanBoard.Decay.Test

variable {n : ℕ}

/-- The factor `e^(-4π²νt)`. -/
noncomputable def fade (nu t : ℝ) : ℝ := Real.exp (-(4 * Real.pi ^ 2 * nu * t))

/-- Layers that slide along `e_i`, with the wind `c`. -/
noncomputable def layers (nu : ℝ) (c : Space n) (i j : Fin n) (x : Space n) (t : ℝ) : Space n :=
  c + (fade nu t * Real.sin (2 * Real.pi * (x j - c j * t))) • EuclideanSpace.single i 1

private lemma angle (s : ℝ) (j : Fin n) (x : Space n) : HasFDerivAt (fun x : Space n => 2 * Real.pi * (x j - s))
    ((2 * Real.pi) • (EuclideanSpace.proj j : Space n →L[ℝ] ℝ)) x :=
  ((EuclideanSpace.proj j : Space n →L[ℝ] ℝ).hasFDerivAt.sub_const s).const_mul _

/-- The matrix that sends `e_j` to `e_i`. -/
private noncomputable def E (i j : Fin n) : Space n →L[ℝ] Space n :=
  (EuclideanSpace.proj j : Space n →L[ℝ] ℝ).smulRight (EuclideanSpace.single i 1)

private lemma layers_fderiv (nu : ℝ) (c : Space n) (i j : Fin n) (t : ℝ) (x : Space n) :
    HasFDerivAt (layers nu c i j · t)
      ((fade nu t * (2 * Real.pi) * Real.cos (2 * Real.pi * (x j - c j * t))) • E i j) x := by
  have h := (((angle (c j * t) j x).sin.const_mul (fade nu t)).smul_const
    (EuclideanSpace.single i (1 : ℝ) : Space n)).const_add c
  refine h.congr_fderiv ?_
  ext y k
  simp [E]
  ring

private lemma layers_fderiv2 (nu : ℝ) (c : Space n) (i j : Fin n) (t : ℝ) (x : Space n) :
    HasFDerivAt (fderiv ℝ (layers nu c i j · t))
      ((-(fade nu t * (2 * Real.pi) ^ 2 * Real.sin (2 * Real.pi * (x j - c j * t))) •
        (EuclideanSpace.proj j : Space n →L[ℝ] ℝ)).smulRight (E i j)) x := by
  rw [show fderiv ℝ (layers nu c i j · t) = _ from funext fun x => (layers_fderiv nu c i j t x).fderiv]
  have h := ((angle (c j * t) j x).cos.const_mul (fade nu t * (2 * Real.pi))).smul_const (E i j)
  refine h.congr_fderiv ?_
  congr 1
  ext y
  simp
  ring

private lemma layers_laplacian (nu : ℝ) (c : Space n) (i j : Fin n) (t : ℝ) (x : Space n) :
    Δ (layers nu c i j · t) x = -(fade nu t * (2 * Real.pi) ^ 2 * Real.sin (2 * Real.pi * (x j - c j * t))) •
      EuclideanSpace.single i (1 : ℝ) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin n) ℝ)]
  refine (Finset.sum_eq_single j (fun k _ hk => ?_) (by simp)).trans ?_
  rotate_left
  · simp [iteratedFDeriv_two_apply, (layers_fderiv2 nu c i j t x).fderiv, E]
  · simp [iteratedFDeriv_two_apply, (layers_fderiv2 nu c i j t x).fderiv, E, hk.symm]

private lemma layers_time (nu : ℝ) (c : Space n) (i j : Fin n) (t : ℝ) (x : Space n) :
    HasDerivAt (layers nu c i j x ·)
      ((fade nu t * -(4 * Real.pi ^ 2 * nu) * Real.sin (2 * Real.pi * (x j - c j * t)) +
        fade nu t * (Real.cos (2 * Real.pi * (x j - c j * t)) * (2 * Real.pi * -(c j)))) •
          EuclideanSpace.single i (1 : ℝ)) t := by
  have h1 : HasDerivAt (fun t : ℝ => -(4 * Real.pi ^ 2 * nu * t)) (-(4 * Real.pi ^ 2 * nu)) t := by
    simpa [neg_mul] using (hasDerivAt_id t).const_mul (-(4 * Real.pi ^ 2 * nu))
  have h2 : HasDerivAt (fun t : ℝ => 2 * Real.pi * (x j - c j * t)) (2 * Real.pi * -(c j)) t := by
    simpa using (((hasDerivAt_id t).const_mul (c j)).const_sub (x j)).const_mul (2 * Real.pi)
  exact ((h1.exp.mul h2.sin).smul_const (EuclideanSpace.single i (1 : ℝ) : Space n)).const_add c

private lemma layers_smooth (nu : ℝ) (c : Space n) (i j : Fin n) :
    ContDiff ℝ ∞ fun z : Space n × ℝ => layers nu c i j z.1 z.2 := by
  unfold layers fade
  fun_prop

/-- It is an exact solution with pressure 0. -/
theorem layers_nsOn (nu : ℝ) (c : Space n) {i j : Fin n} (hij : i ≠ j) {J : Set ℝ} (hJ : UniqueDiffOn ℝ J) :
    NSOn nu J (layers nu c i j) fun _ _ => 0 := fun t ht => by
  refine ⟨fun x => ?_, fun x => ?_, fun x => (layers_smooth nu c i j).contDiffWithinAt,
    fun x => contDiffWithinAt_const, fun x k => ?_, fun _ _ => rfl⟩
  · rw [(layers_time nu c i j t x).hasDerivWithinAt.derivWithin (hJ t ht), (layers_fderiv nu c i j t x).fderiv,
      layers_laplacian]
    ext k
    simp [E, layers, gradient, hij.symm]
    split_ifs <;> ring_nf
  · rw [divergence_eq_sum, (layers_fderiv nu c i j t x).fderiv]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k = j
    · subst hk
      simp [E, hij.symm]
    · simp [E, Ne.symm hk]
  · by_cases hk : j = k
    · subst hk
      have e : 2 * Real.pi * (x j + 1 - c j * t) = 2 * Real.pi * (x j - c j * t) + 2 * Real.pi := by ring
      simp [layers, e]
    · simp [layers, hk]

/-! ### Its mean and its energy -/

private lemma integral_sin (s : ℝ) (j : Fin n) : ∫ x in box n, Real.sin (2 * Real.pi * (x j - s)) = 0 := by
  have hp : IsOnePeriodic fun x : Space n => -(2 * Real.pi)⁻¹ * Real.cos (2 * Real.pi * (x j - s)) := fun x k => by
    by_cases hk : j = k
    · subst hk
      have e : 2 * Real.pi * (x j + 1 - s) = 2 * Real.pi * (x j - s) + 2 * Real.pi := by ring
      simp [e]
    · simp [hk]
  rw [← integral_box_fderiv (by fun_prop) hp j]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [((angle s j x).cos.const_mul (-(2 * Real.pi)⁻¹)).fderiv]
  simp
  field_simp

private lemma integral_sin_sq (s : ℝ) (j : Fin n) : ∫ x in box n, Real.sin (2 * Real.pi * (x j - s)) ^ 2 = 1 / 2 := by
  -- `sin² θ = 1/2 - (sin θ cos θ)' / (4π)`
  have hp : IsOnePeriodic fun x : Space n =>
      Real.sin (2 * Real.pi * (x j - s)) * Real.cos (2 * Real.pi * (x j - s)) := fun x k => by
    by_cases hk : j = k
    · subst hk
      have e : 2 * Real.pi * (x j + 1 - s) = 2 * Real.pi * (x j - s) + 2 * Real.pi := by ring
      simp [e]
    · simp [hk]
  have hs : ContDiff ℝ 1 fun x : Space n =>
      Real.sin (2 * Real.pi * (x j - s)) * Real.cos (2 * Real.pi * (x j - s)) := by fun_prop
  have h := integral_box_fderiv hs hp j
  have e : ∀ x : Space n, Real.sin (2 * Real.pi * (x j - s)) ^ 2 = 1 / 2 - (4 * Real.pi)⁻¹ *
      fderiv ℝ (fun x : Space n => Real.sin (2 * Real.pi * (x j - s)) * Real.cos (2 * Real.pi * (x j - s))) x
        (EuclideanSpace.single j 1) := fun x => by
    have h3 : HasFDerivAt (fun x : Space n =>
      Real.sin (2 * Real.pi * (x j - s)) * Real.cos (2 * Real.pi * (x j - s))) _ x :=
      (angle s j x).sin.mul (angle s j x).cos
    rw [h3.fderiv]
    have := Real.sin_sq_add_cos_sq (2 * Real.pi * (x j - s))
    simp
    field_simp
    linear_combination 4 * this
  have hi := integrableOn_box ((hs.continuous_fderiv one_ne_zero).clm_apply
    (continuous_const (y := (EuclideanSpace.single j (1 : ℝ) : Space n))))
  simp only [e]
  rw [integral_sub (integrableOn_box continuous_const) (hi.const_mul _), integral_const_mul, h, integral_box_const]
  simp

/-- Its mean velocity is the wind, at every time. -/
theorem layers_mean (nu : ℝ) (c : Space n) (i j : Fin n) (t : ℝ) : ∫ x in box n, layers nu c i j x t = c := by
  have h : Continuous fun x : Space n =>
      (fade nu t * Real.sin (2 * Real.pi * (x j - c j * t))) • (EuclideanSpace.single i 1 : Space n) := by fun_prop
  simp only [layers]
  rw [integral_add (integrableOn_box continuous_const) (integrableOn_box h), integral_box_const, integral_smul_const,
    integral_const_mul, integral_sin]
  simp

/-- The energy of its deviation from the mean, at every time. -/
theorem layers_energy (nu : ℝ) (c : Space n) (i j : Fin n) (t : ℝ) :
    ∫ x in box n, ‖layers nu c i j x t - c‖ ^ 2 = Real.exp (-(8 * Real.pi ^ 2 * nu * t)) / 2 := by
  have e : ∀ x, ‖layers nu c i j x t - c‖ ^ 2 =
      Real.exp (-(8 * Real.pi ^ 2 * nu * t)) * Real.sin (2 * Real.pi * (x j - c j * t)) ^ 2 := fun x => by
    have h : fade nu t ^ 2 = Real.exp (-(8 * Real.pi ^ 2 * nu * t)) := by
      rw [fade, ← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    rw [layers, add_sub_cancel_left, norm_smul, ← h]
    simp [mul_pow]
  simp only [e]
  rw [integral_const_mul, integral_sin_sq]
  ring

/-- `comes_to_rest` applies to this flow, and there it is an equality at every time. -/
theorem rate_attained {nu T : ℝ} (hnu : 0 ≤ nu) (hT : 0 < T) (c : Space n) {i j : Fin n} (hij : i ≠ j) :
    (∀ t ∈ Icc 0 T, (∫ x in box n, ‖layers nu c i j x t - ∫ y in box n, layers nu c i j y 0‖ ^ 2) ≤
      Real.exp (-(8 * Real.pi ^ 2 * nu * t)) *
        ∫ x in box n, ‖layers nu c i j x 0 - ∫ y in box n, layers nu c i j y 0‖ ^ 2) ∧
    ∀ t, (∫ x in box n, ‖layers nu c i j x t - ∫ y in box n, layers nu c i j y 0‖ ^ 2) =
      Real.exp (-(8 * Real.pi ^ 2 * nu * t)) *
        ∫ x in box n, ‖layers nu c i j x 0 - ∫ y in box n, layers nu c i j y 0‖ ^ 2 := by
  refine ⟨fun t ht => comes_to_rest hnu hT (layers_nsOn nu c hij (uniqueDiffOn_Icc hT)) ht, fun t => ?_⟩
  rw [layers_mean, layers_energy, layers_energy]
  simp
  ring

/-- **The rate is sharp:** in every dimension from 2 on, a rate `r` that serves for all flows is at most `8 π²`. -/
theorem rate_sharp (hn : 2 ≤ n) {nu T r : ℝ} (hnu : 0 < nu) (hT : 0 < T)
    (hr : ∀ (v : Space n → ℝ → Space n) (p : Space n → ℝ → ℝ), NSOn nu (Icc 0 T) v p → ∀ t ∈ Icc 0 T,
      (∫ x in box n, ‖v x t - ∫ y in box n, v y 0‖ ^ 2) ≤
        Real.exp (-(r * nu * t)) * ∫ x in box n, ‖v x 0 - ∫ y in box n, v y 0‖ ^ 2) : r ≤ 8 * Real.pi ^ 2 := by
  have hij : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
  have h := hr _ _ (layers_nsOn nu 0 hij (uniqueDiffOn_Icc hT)) T ⟨hT.le, le_rfl⟩
  rw [layers_mean, layers_energy, layers_energy] at h
  have h1 : Real.exp (-(8 * Real.pi ^ 2 * nu * T)) ≤ Real.exp (-(r * nu * T)) := by
    simp at h
    linarith
  have h2 := Real.exp_le_exp.1 h1
  have h3 : r * (nu * T) ≤ 8 * Real.pi ^ 2 * (nu * T) := by linarith
  exact le_of_mul_le_mul_right h3 (by positivity)

/-- The flow really moves: with friction or without, its velocity is not the same everywhere. -/
theorem layers_not_const (nu : ℝ) (c : Space n) (i j : Fin n) (t : ℝ) : ∃ x, layers nu c i j x t ≠ c := by
  by_contra! h
  have := layers_energy nu c i j t
  simp only [h, sub_self] at this
  have hp := Real.exp_pos (-(8 * Real.pi ^ 2 * nu * t))
  simp at this
  linarith

/-- In the plane and in space, with a wind of speed 1 across the layers. -/
example {nu T : ℝ} (hnu : 0 ≤ nu) (hT : 0 < T) :=
  And.intro (rate_attained (n := 2) (i := 0) (j := 1) hnu hT (EuclideanSpace.single 1 1) (by decide))
    (rate_attained (n := 3) (i := 0) (j := 1) hnu hT (EuclideanSpace.single 1 1) (by decide))

end LeanBoard.Decay.Test
