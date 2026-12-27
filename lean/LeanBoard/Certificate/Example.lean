import Mathlib
import LeanBoard.Certificate.Theorem
import LeanBoard.Decay.RestTest
import LeanBoard.Proofs.SpaceCertificate

/-!
# Two certificates with numbers: three crossed waves

Viscosity `ν = 1`, and the waves `(sin 2πx₁, sin 2πx₂, sin 2πx₀)`, each carried by the next, with a strength `a`. The
approximate flow is as simple as it can be: each wave fades by itself, `w(x, t) = a e^(-4π²t) (sin 2πx₁, sin 2πx₂,
sin 2πx₀)`, with pressure 0. It is not an exact flow, for any pressure (`not_exact`): the waves push each other, and `w`
forgets that. What `w` misses is small enough. We do it for two strengths.

**Strength 3/10, from the trusted theorem** `ClayNavierStokes.space_certificate` (`gentle_global`). The numbers are
`G = 19/10`, `H = 12`, `R = 1/3` and `T = 7/100`; the time needed is `E/2 = 27/400 = 0.0675`. The left side of the
inequality is `e^2.282 · 7/100`, about 0.69, and 16 is allowed. In Lean: it is below 1 (`gentle_room`).

**Strength 1, from the finer form** `certificate_global_log` (`waves_global`), because constants are too rough here.
With `g = e^(-4π²t)` the bounds are `G = 2πg`, `H = 4π²g` and `R = 4π²g⁴`, and

  `B(t) = e^((2/π + 2)(1 - g) + 2t) (1/25 + (3/4)(1 - g⁴))`

grows fast enough, and stays below 16 up to the time `T = 1/10`. That is late enough: here trouble could only come
before the time `(1 + log(6π²)) / (8π²)`, about 0.064. The proof shows `B ≤ 15.9` with rough estimates; the largest
value of `B` is about 12.8 (a calculation, not proved here). For waves a tenth stronger, a `B` of this form would be too
large.

**Were these starts settled before? Yes, on paper.** The examples show how a certificate works. They are not flows that
nobody could settle before. *Toromi* (Adam Hyland, 10 December 2026) has a theorem for small starts in Lean,
`global_of_strict_entry`: with viscosity 1 and period `2π`, the sum of `|û(k)| / |k|` over all waves must be below 2. In
those units our start is `(a/2π) (sin y₁, sin y₂, sin y₀)`: six waves with `|k| = 1` and `|û(k)| = a/4π`. So the sum is
`3a/2π`, about 0.48 for `a = 1` and 0.14 for `a = 3/10`, and his theorem reaches up to `a = 4π/3`, about 4.2. This
conversion is by hand; it is not checked in Lean.

**Do our own other theorems give these starts?** Not `ns3d_slow_global`: it asks `∫ ‖∇u₀‖² ≤ 1`, and here the integral
is above 1.7 for `a = 3/10` (`gentle_steep`) and above 19 for `a = 1` (`waves_steep`). Not `ns3d_same_height_global` or
`ns3d_height_independent_global`: they ask that the start is the same along one axis, and these change along every line,
whatever its direction (`waves_change`, `gentle_change`). This does not settle the prize problem.
-/

open Set MeasureTheory Filter Topology ClayNavierStokes LeanBoard.NS3D LeanBoard.BKM LeanBoard.Decay
  LeanBoard.Decay.Test
open scoped ContDiff Laplacian

namespace LeanBoard.Certificate.Example

/-- The start: three crossed waves of strength 1. -/
noncomputable def waves (x : Space 3) : Space 3 :=
  !₂[Real.sin (2 * Real.pi * x 1), Real.sin (2 * Real.pi * x 2), Real.sin (2 * Real.pi * x 0)]

/-- How much of a wave is left at the time `t`. -/
noncomputable def left (t : ℝ) : ℝ := Real.exp (-(4 * Real.pi ^ 2 * t))

/-- The approximate flow with strength `a`: each wave fades by itself. -/
noncomputable def approx (a : ℝ) (x : Space 3) (t : ℝ) : Space 3 := (a * left t) • waves x

/-! ### Derivatives in space -/

private lemma waves_apply (x : Space 3) (i : Fin 3) : waves x i = Real.sin (2 * Real.pi * x (i + 1)) := by
  fin_cases i <;> rfl

private lemma waves_eq :
    waves = fun x => ∑ i : Fin 3, Real.sin (2 * Real.pi * x (i + 1)) • EuclideanSpace.single i 1 := by
  funext x
  ext j
  simp [waves_apply, Finset.sum_apply, Pi.single_apply]

private lemma waves_smooth : ContDiff ℝ ∞ waves := by
  rw [waves_eq]
  fun_prop

/-- The matrix that sends `e_(i+1)` to `e_i`. -/
private noncomputable def turn (i : Fin 3) : Space 3 →L[ℝ] Space 3 :=
  (EuclideanSpace.proj (i + 1) : Space 3 →L[ℝ] ℝ).smulRight (EuclideanSpace.single i 1)

private noncomputable def slope (x : Space 3) : Space 3 →L[ℝ] Space 3 :=
  ∑ i : Fin 3, (2 * Real.pi * Real.cos (2 * Real.pi * x (i + 1))) • turn i

private noncomputable def bend (x : Space 3) : Space 3 →L[ℝ] Space 3 →L[ℝ] Space 3 :=
  ∑ i : Fin 3, ((-(4 * Real.pi ^ 2 * Real.sin (2 * Real.pi * x (i + 1)))) •
    (EuclideanSpace.proj (i + 1) : Space 3 →L[ℝ] ℝ)).smulRight (turn i)

private lemma slope_apply (x d : Space 3) (i : Fin 3) :
    slope x d i = 2 * Real.pi * Real.cos (2 * Real.pi * x (i + 1)) * d (i + 1) := by
  fin_cases i <;> simp [slope, turn, Fin.sum_univ_three]

private lemma bend_apply (x a b : Space 3) (i : Fin 3) :
    bend x a b i = -(4 * Real.pi ^ 2 * Real.sin (2 * Real.pi * x (i + 1))) * a (i + 1) * b (i + 1) := by
  fin_cases i <;> simp [bend, turn, Fin.sum_univ_three]

private lemma angle (j : Fin 3) (x : Space 3) : HasFDerivAt (fun x : Space 3 => 2 * Real.pi * x j)
    ((2 * Real.pi) • (EuclideanSpace.proj j : Space 3 →L[ℝ] ℝ)) x :=
  (EuclideanSpace.proj j : Space 3 →L[ℝ] ℝ).hasFDerivAt.const_mul _

private lemma waves_fderiv (x : Space 3) : HasFDerivAt waves (slope x) x := by
  rw [waves_eq]
  refine (HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
    (angle (i + 1) x).sin.smul_const (EuclideanSpace.single i (1 : ℝ) : Space 3)).congr_fderiv ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  ext d k
  simp [turn]
  ring_nf

private lemma slope_fderiv (x : Space 3) : HasFDerivAt slope (bend x) x := by
  refine (HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
    ((angle (i + 1) x).cos.const_mul (2 * Real.pi)).smul_const (turn i)).congr_fderiv ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  ext d
  simp
  ring

private lemma fderiv_waves : fderiv ℝ waves = slope := funext fun x => (waves_fderiv x).fderiv

private lemma approx_fderiv (a t : ℝ) (x : Space 3) :
    HasFDerivAt (approx a · t) ((a * left t) • slope x) x := (waves_fderiv x).const_smul (a * left t)

private lemma approx_fderiv2 (a t : ℝ) (x : Space 3) :
    HasFDerivAt (fderiv ℝ (approx a · t)) ((a * left t) • bend x) x := by
  rw [show fderiv ℝ (approx a · t) = fun x => (a * left t) • slope x from
    funext fun x => (approx_fderiv a t x).fderiv]
  exact (slope_fderiv x).const_smul (a * left t)

private lemma approx_smooth (a : ℝ) : ContDiff ℝ ∞ fun z : Space 3 × ℝ => approx a z.1 z.2 := by
  unfold approx left
  exact (by fun_prop : ContDiff ℝ ∞ fun z : Space 3 × ℝ => a * Real.exp (-(4 * Real.pi ^ 2 * z.2))).smul
    (waves_smooth.comp contDiff_fst)

private lemma waves_laplacian (x : Space 3) : Δ waves x = -(4 * Real.pi ^ 2) • waves x := by
  rw [laplacian_eq waves_smooth]
  have h : ∀ k, D k (D k waves) x = bend x (EuclideanSpace.single k 1) (EuclideanSpace.single k 1) := fun k => by
    change fderiv ℝ (fun y => fderiv ℝ waves y (EuclideanSpace.single k 1)) x (EuclideanSpace.single k 1) = _
    rw [fderiv_waves,
      ((slope_fderiv x).clm_apply (hasFDerivAt_const (EuclideanSpace.single k (1 : ℝ) : Space 3) x)).fderiv]
    simp
  ext i
  simp only [h]
  simp [Finset.sum_apply, bend_apply, waves_apply]

private lemma waves_periodic : IsOnePeriodic waves := fun x k => by
  ext i
  rw [waves_apply, waves_apply]
  by_cases hk : i + 1 = k
  · subst hk
    have e : 2 * Real.pi * (x (i + 1) + 1) = 2 * Real.pi * x (i + 1) + 2 * Real.pi := by ring
    simp [e]
  · simp [hk]

private lemma approx_div (a t : ℝ) (x : Space 3) : divergence (approx a · t) x = 0 := by
  rw [divergence_eq]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [D, (approx_fderiv a t x).fderiv]
  simp [slope_apply]

private lemma left_zero : left 0 = 1 := by simp [left]

private lemma left_deriv (t : ℝ) : HasDerivAt left (left t * -(4 * Real.pi ^ 2)) t := by
  have : HasDerivAt (fun t : ℝ => -(4 * Real.pi ^ 2 * t)) (-(4 * Real.pi ^ 2)) t := by
    simpa using ((hasDerivAt_id t).const_mul (4 * Real.pi ^ 2)).fun_neg
  exact this.exp

/-- The start is allowed, at every strength: smooth, periodic, and without divergence. -/
theorem start_ok (a : ℝ) : InitialVelocityConditionPeriodic fun x => a • waves x :=
  ⟨⟨fun x => by simpa [approx, left_zero] using approx_div a 0 x, waves_smooth.const_smul a⟩,
    fun x i => congrArg (a • ·) (waves_periodic x i)⟩

theorem waves_ok : InitialVelocityConditionPeriodic waves := by simpa using start_ok 1

theorem approx_isApprox (a T : ℝ) : IsApprox T (approx a) fun _ _ => 0 :=
  ⟨(approx_smooth a).contDiffOn, contDiffOn_const, fun t _ x i => congrArg ((a * left t) • ·) (waves_periodic x i),
    fun _ _ _ _ => rfl, fun t _ => approx_div a t⟩

/-! ### The three bounds -/

private lemma slope_le (x : Space 3) : ‖slope x‖ ≤ 2 * Real.pi := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun d => (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq d,
    ← Equiv.sum_comp (Equiv.addRight (1 : Fin 3)) (fun i => d i ^ 2), Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [slope_apply, Equiv.coe_addRight, mul_pow, mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact mul_le_of_le_one_right (by positivity) (Real.cos_sq_le_one _)

private lemma bend_le (x : Space 3) : ‖bend x‖ ≤ 4 * Real.pi ^ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun a b =>
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [mul_pow, mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq b,
    ← Equiv.sum_comp (Equiv.addRight (1 : Fin 3)) (fun i => b i ^ 2), Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [bend_apply, Equiv.coe_addRight, mul_pow, mul_pow, neg_sq, mul_pow]
  refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ ?_ (sq_nonneg _) (by positivity)) (sq_nonneg _)
  · exact mul_le_of_le_one_right (by positivity) (Real.sin_sq_le_one _)
  · rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.single_le_sum (f := fun i => a i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _)

private lemma left_pos (t : ℝ) : 0 < left t := Real.exp_pos _

private lemma left_le {t : ℝ} (ht : 0 ≤ t) : left t ≤ 1 := Real.exp_le_one_iff.2 (by
  have : 0 ≤ 4 * Real.pi ^ 2 * t := by positivity
  linarith)

private lemma first_le {a : ℝ} (ha : 0 ≤ a) (t : ℝ) (x : Space 3) :
    ‖fderiv ℝ (approx a · t) x‖ ≤ 2 * Real.pi * (a * left t) := by
  have h := mul_nonneg ha (left_pos t).le
  rw [(approx_fderiv a t x).fderiv, norm_smul, Real.norm_of_nonneg h, mul_comm]
  exact mul_le_mul_of_nonneg_right (slope_le x) h

private lemma second_le {a : ℝ} (ha : 0 ≤ a) (t : ℝ) (x : Space 3) :
    ‖fderiv ℝ (fderiv ℝ (approx a · t)) x‖ ≤ 4 * Real.pi ^ 2 * (a * left t) := by
  have h := mul_nonneg ha (left_pos t).le
  rw [(approx_fderiv2 a t x).fderiv]
  refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
  rw [Real.norm_of_nonneg h, mul_comm]
  exact mul_le_mul_of_nonneg_right (bend_le x) h

/-- What the approximate flow misses: the waves carry each other. -/
theorem residual_eq (a : ℝ) {T t : ℝ} (hT : 0 < T) (ht : t ∈ Icc 0 T) (x : Space 3) (i : Fin 3) :
    ClayNavierStokes.residual 1 T (approx a) (fun _ _ => 0) x t i = (a * left t) ^ 2 * (2 * Real.pi) *
      (Real.cos (2 * Real.pi * x (i + 1)) * Real.sin (2 * Real.pi * x (i + 1 + 1))) := by
  have h2 : derivWithin (approx a x ·) (Icc 0 T) t = (a * (left t * -(4 * Real.pi ^ 2))) • waves x :=
    (((left_deriv t).const_mul a).smul_const (waves x)).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hT t ht)
  have h3 : Δ (approx a · t) x = (a * left t) • Δ waves x :=
    InnerProductSpace.laplacian_smul (a * left t) (waves_smooth.contDiffAt.of_le (by simp))
  rw [ClayNavierStokes.residual, h2, h3, waves_laplacian, (approx_fderiv a t x).fderiv]
  simp [gradient, approx, slope_apply, waves_apply]
  ring

private lemma residual_le (a : ℝ) {T t : ℝ} (hT : 0 < T) (ht : t ∈ Icc 0 T) :
    ∫ x in box 3, ‖ClayNavierStokes.residual 1 T (approx a) (fun _ _ => 0) x t‖ ^ 2 ≤
      4 * Real.pi ^ 2 * (a * left t) ^ 4 := by
  have h : ∀ x : Space 3, ‖ClayNavierStokes.residual 1 T (approx a) (fun _ _ => 0) x t‖ ^ 2 ≤
      4 * Real.pi ^ 2 * (a * left t) ^ 4 := fun x => by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [residual_eq a hT ht]
    generalize a * left t = b
    simp only [mul_pow, ← Finset.mul_sum, Real.cos_sq']
    have key : ∑ i : Fin 3, (1 - Real.sin (2 * Real.pi * x (i + 1)) ^ 2) * Real.sin (2 * Real.pi * x (i + 1 + 1)) ^ 2
        ≤ 1 := by
      rw [Fin.sum_univ_three]
      change (1 - Real.sin (2 * Real.pi * x 1) ^ 2) * Real.sin (2 * Real.pi * x 2) ^ 2 +
        (1 - Real.sin (2 * Real.pi * x 2) ^ 2) * Real.sin (2 * Real.pi * x 0) ^ 2 +
        (1 - Real.sin (2 * Real.pi * x 0) ^ 2) * Real.sin (2 * Real.pi * x 1) ^ 2 ≤ 1
      have a1 := Real.sin_sq_le_one (2 * Real.pi * x 0)
      have b1 := Real.sin_sq_le_one (2 * Real.pi * x 1)
      have c1 := Real.sin_sq_le_one (2 * Real.pi * x 2)
      have a0 := sq_nonneg (Real.sin (2 * Real.pi * x 0))
      have b0 := sq_nonneg (Real.sin (2 * Real.pi * x 1))
      have c0 := sq_nonneg (Real.sin (2 * Real.pi * x 2))
      generalize Real.sin (2 * Real.pi * x 0) ^ 2 = a at *
      generalize Real.sin (2 * Real.pi * x 1) ^ 2 = b at *
      generalize Real.sin (2 * Real.pi * x 2) ^ 2 = c at *
      nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 b1)) (sub_nonneg.2 c1),
        mul_nonneg (mul_nonneg a0 b0) c0]
    calc _ ≤ (b ^ 2) ^ 2 * (2 ^ 2 * Real.pi ^ 2) * 1 := mul_le_mul_of_nonneg_left key (by positivity)
      _ = _ := by ring
  by_cases hi : IntegrableOn (fun x => ‖ClayNavierStokes.residual 1 T (approx a) (fun _ _ => 0) x t‖ ^ 2) (box 3)
  · exact (integral_mono hi (integrableOn_box continuous_const) h).trans_eq (integral_box_const _)
  · rw [integral_undef hi]
    positivity

/-! ### The start: its mean, its energy, its steepness -/

private lemma waves_layers (x : Space 3) :
    waves x = layers 0 0 0 1 x 0 + layers 0 0 1 2 x 0 + layers 0 0 2 0 x 0 := by
  ext i
  fin_cases i <;> simp [waves, layers, fade]

private lemma layers_cont (i j : Fin 3) : Continuous fun x : Space 3 => layers 0 0 i j x 0 := by
  unfold layers
  fun_prop

private lemma waves_mean : ∫ x in box 3, waves x = 0 := by
  have c := layers_cont
  have c' : Continuous fun x : Space 3 => layers 0 0 0 1 x 0 + layers 0 0 1 2 x 0 := (c 0 1).add (c 1 2)
  simp only [waves_layers]
  rw [integral_add (integrableOn_box c') (integrableOn_box (c 2 0)),
    integral_add (integrableOn_box (c 0 1)) (integrableOn_box (c 1 2)), layers_mean, layers_mean, layers_mean]
  simp

private lemma waves_energy : ∫ x in box 3, ‖waves x‖ ^ 2 = 3 / 2 := by
  have e : ∀ x, ‖waves x‖ ^ 2 =
      ‖layers 0 (0 : Space 3) 0 1 x 0 - 0‖ ^ 2 + ‖layers 0 (0 : Space 3) 1 2 x 0 - 0‖ ^ 2 +
        ‖layers 0 (0 : Space 3) 2 0 x 0 - 0‖ ^ 2 := fun x => by
    simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, waves, layers, fade]
  have c : ∀ i j : Fin 3, Continuous fun x => ‖layers 0 (0 : Space 3) i j x 0 - 0‖ ^ 2 := fun i j =>
    ((layers_cont i j).sub continuous_const).norm.pow 2
  have c' : Continuous fun x => ‖layers 0 (0 : Space 3) 0 1 x 0 - 0‖ ^ 2 + ‖layers 0 (0 : Space 3) 1 2 x 0 - 0‖ ^ 2 :=
    (c 0 1).add (c 1 2)
  simp only [e]
  rw [integral_add (integrableOn_box c') (integrableOn_box (c 2 0)),
    integral_add (integrableOn_box (c 0 1)) (integrableOn_box (c 1 2)), layers_energy, layers_energy, layers_energy]
  norm_num

/-- **The start is far too steep for `ns3d_slow_global`,** which asks that this integral is at most `ν² = 1`. -/
theorem waves_steep : 19 < ∫ x in {x : Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, ‖fderiv ℝ waves x‖ ^ 2 := by
  have hc := waves_smooth.continuous_fderiv (by simp)
  have h1 := poincare_box (waves_smooth.of_le (by simp)) waves_periodic
  simp only [waves_mean, sub_zero, waves_energy] at h1
  have h2 : ∀ i : Fin 3, ∫ x in box 3, ‖fderiv ℝ waves x (EuclideanSpace.single i 1)‖ ^ 2 ≤
      ∫ x in box 3, ‖fderiv ℝ waves x‖ ^ 2 := fun i =>
    integral_mono (integrableOn_box ((hc.clm_apply continuous_const).norm.pow 2)) (integrableOn_box (hc.norm.pow 2))
      fun x => pow_le_pow_left₀ (norm_nonneg _)
        (by simpa using (fderiv ℝ waves x).le_opNorm (EuclideanSpace.single i 1)) 2
  have h3 := h1.trans (Finset.sum_le_sum fun i _ => h2 i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at h3
  change 19 < ∫ x in box 3, ‖fderiv ℝ waves x‖ ^ 2
  nlinarith [Real.pi_gt_d2]

/-- **The start changes along every line,** whatever its direction. So no axis can be called the height. -/
theorem waves_change {d : Space 3} (hd : d ≠ 0) : ∃ (x : Space 3) (h : ℝ), waves (x + h • d) ≠ waves x := by
  by_contra! hc
  refine hd ?_
  have h1 : slope 0 d = 0 := by
    have h2 := ((waves_fderiv 0).differentiableAt.lineDeriv_eq_fderiv (v := d)).symm
    rw [(waves_fderiv 0).fderiv, lineDeriv] at h2
    rw [h2]
    simp only [hc 0, deriv_const]
  have h3 : ∀ i : Fin 3, d (i + 1) = 0 := fun i => by
    have := congrArg (fun v : Space 3 => v i) h1
    simpa [slope_apply, Real.pi_ne_zero] using this
  ext i
  simpa using h3 (i - 1)

private lemma cross (c : ℝ) (i j k : Fin 3) : D i (fun x : Space 3 => c *
    (Real.cos (2 * Real.pi * x j) * Real.sin (2 * Real.pi * x k))) 0 =
      c * (2 * Real.pi * (EuclideanSpace.single i (1 : ℝ) : Space 3) k) := by
  have h : HasFDerivAt (fun x : Space 3 => c *
      (Real.cos (2 * Real.pi * x j) * Real.sin (2 * Real.pi * x k))) _ 0 :=
    ((angle j 0).cos.mul (angle k 0).sin).const_mul c
  rw [D, h.fderiv]
  simp

/-- **The approximate flow is not an exact one,** at any strength, for any pressure and on any `[0, T]`. -/
theorem not_exact {a T : ℝ} (ha : a ≠ 0) (hT : 0 < T) : ¬ ∃ p, NSOn 1 (Icc 0 T) (approx a) p := by
  rintro ⟨p, h⟩
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have sp := slice_contDiff h0 (h 0 h0).pre
  -- if it were, the residual would be a gradient
  have h1 : ∀ i x, D i (p · 0) x = -(a ^ 2 * (2 * Real.pi)) *
      (Real.cos (2 * Real.pi * x (i + 1)) * Real.sin (2 * Real.pi * x (i + 1 + 1))) := fun i x => by
    have h2 := residual_eq a hT h0 x i
    have h3 : ClayNavierStokes.residual 1 T (approx a) (fun _ _ => 0) x 0 = -gradient (p · 0) x := by
      rw [ClayNavierStokes.residual, (h 0 h0).eqn x]
      simp [gradient]
    rw [h3, left_zero, mul_one] at h2
    rw [← gradient_apply]
    simp only [PiLp.neg_apply] at h2
    linarith
  -- but its mixed derivatives do not agree at the point 0
  have h4 := congrFun (D_comm sp 2 0) 0
  rw [show D 0 (p · 0) = _ from funext (h1 0), show D 2 (p · 0) = _ from funext (h1 2)] at h4
  rw [cross, cross] at h4
  simp [Real.pi_ne_zero, ha] at h4

/-! ### The barrier for strength 1 -/

private noncomputable def rise (t : ℝ) : ℝ := (2 / Real.pi + 2) * (1 - left t) + 2 * t

private noncomputable def barrier (t : ℝ) : ℝ := Real.exp (rise t) * (1 / 25 + 3 / 4 * (1 - left t ^ 4))

private lemma barrier_deriv (t : ℝ) : HasDerivAt barrier
    ((4 * (2 * Real.pi * left t) + 2 * (4 * Real.pi ^ 2 * left t) + 2) * barrier t +
      Real.exp (rise t) * (12 * Real.pi ^ 2 * left t ^ 4)) t := by
  have h1 : HasDerivAt rise ((2 / Real.pi + 2) * -(left t * -(4 * Real.pi ^ 2)) + 2) t := by
    have h2 := (((left_deriv t).const_sub 1).const_mul (2 / Real.pi + 2)).fun_add ((hasDerivAt_id t).const_mul 2)
    simp only [id, mul_one] at h2
    exact h2
  have h3 := ((((left_deriv t).fun_pow 4).const_sub 1).const_mul (3 / 4)).const_add (1 / 25)
  refine (h1.exp.mul h3).congr_deriv ?_
  rw [barrier]
  field_simp
  push_cast
  ring

private lemma barrier_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 10)) : barrier t ≤ 15.9 := by
  have h0 := left_pos t
  have h1 := left_le ht.1
  have hp : 2 / Real.pi ≤ 4 / 5 := by
    rw [div_le_iff₀ Real.pi_pos]
    linarith [Real.pi_gt_three]
  have hp0 : 0 < 2 / Real.pi := by positivity
  have hr : rise t ≤ 3 := by
    rw [rise]
    nlinarith [ht.2, mul_nonneg (by linarith : 0 ≤ 2 / Real.pi + 2) h0.le]
  have he : Real.exp (rise t) ≤ 20.1 := (Real.exp_le_exp.2 hr).trans (by
    rw [show (3 : ℝ) = (3 : ℕ) * 1 by norm_num, Real.exp_natCast_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 3).trans (by norm_num))
  have h4 : 0 < left t ^ 4 := by positivity
  have h5 : left t ^ 4 ≤ 1 := pow_le_one₀ h0.le h1
  calc barrier t ≤ 20.1 * (1 / 25 + 3 / 4 * 1) :=
        mul_le_mul he (by linarith) (by linarith) (by norm_num)
    _ ≤ 15.9 := by norm_num

/-! ### Strength 1 -/

/-- **Three crossed waves flow smoothly for ever.** With viscosity 1, there is a smooth periodic solution for all times
from the start `(sin 2πx₁, sin 2πx₂, sin 2πx₀)`, in the sense of the Clay statements. The proof is a certificate: the
approximate flow in which each wave fades by itself. This start was in reach before: see the top of this file. -/
theorem waves_global : ∃ v p, NavierStokesExistenceAndSmoothnessPeriodic 1 waves 0 v p := by
  refine certificate_global_log (T := 1 / 10) (G := fun t => 2 * Real.pi * left t)
    (H := fun t => 4 * Real.pi ^ 2 * left t) (R := fun t => 4 * Real.pi ^ 2 * left t ^ 4) (B := barrier) one_pos
    waves_ok (approx_isApprox 1 _) (fun t _ x => by simpa using first_le zero_le_one t x)
    (fun t _ x => by simpa using second_le zero_le_one t x)
    (fun t ht => by simpa using residual_le 1 (by norm_num) ht) ?_
    (fun t _ => (barrier_deriv t).continuousAt.continuousWithinAt) (fun t _ => barrier_deriv t) (fun t ht => ?_)
    (fun t ht => (barrier_le ht).trans (by norm_num)) ?_
  · simp [approx, left_zero, size, barrier, rise]
  · have h0 := left_pos t
    have h1 : left t ^ 4 ≤ 1 := pow_le_one₀ h0.le (left_le ht.1.le)
    have h2 : 1 ≤ Real.exp (rise t) := Real.one_le_exp (by
      have := left_le ht.1.le
      have h3 : 0 ≤ (2 / Real.pi + 2) * (1 - left t) := mul_nonneg (by positivity) (by linarith)
      rw [rise]
      linarith [ht.1])
    have h3 : 0 < barrier t := mul_pos (Real.exp_pos _) (by linarith)
    have h4 : 12 * Real.pi ^ 2 * left t ^ 4 ≤ Real.exp (rise t) * (12 * Real.pi ^ 2 * left t ^ 4) :=
      le_mul_of_one_le_left (by positivity) h2
    simp only [div_one]
    linarith
  · simp only [waves_mean, sub_zero, waves_energy]
    have h1 : Real.log (max 1 (4 * Real.pi ^ 2 * (3 / 2) / 1 ^ 2)) ≤ 5 := by
      rw [Real.log_le_iff_le_exp (lt_max_of_lt_left one_pos)]
      have h2 : (2.7 : ℝ) ^ 5 ≤ Real.exp 5 := by
        rw [show (5 : ℝ) = (5 : ℕ) * 1 by norm_num, Real.exp_natCast_mul]
        exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 5
      refine max_le (Real.one_le_exp (by norm_num)) (le_trans ?_ h2)
      nlinarith [Real.pi_lt_d2, Real.pi_pos]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_gt_three]

/-! ### Strength 3/10, from the trusted theorem -/

/-- The gentler start: the same three waves with strength 3/10. -/
noncomputable def gentle (x : Space 3) : Space 3 := (3 / 10 : ℝ) • waves x

theorem gentle_ok : InitialVelocityConditionPeriodic gentle := start_ok _

/-- **It is still too steep for `ns3d_slow_global`,** which asks that this integral is at most 1. -/
theorem gentle_steep : 1.7 < ∫ x in {x : Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, ‖fderiv ℝ gentle x‖ ^ 2 := by
  have h : ∀ x, ‖fderiv ℝ gentle x‖ ^ 2 = 9 / 100 * ‖fderiv ℝ waves x‖ ^ 2 := fun x => by
    have h1 : fderiv ℝ gentle x = (3 / 10 : ℝ) • slope x := ((waves_fderiv x).const_smul (3 / 10 : ℝ)).fderiv
    rw [h1, (waves_fderiv x).fderiv, norm_smul, mul_pow]
    norm_num
  simp only [h, integral_const_mul]
  linarith [waves_steep]

/-- It changes along every line, whatever its direction. -/
theorem gentle_change {d : Space 3} (hd : d ≠ 0) : ∃ (x : Space 3) (h : ℝ), gentle (x + h • d) ≠ gentle x := by
  obtain ⟨x, h, hx⟩ := waves_change hd
  exact ⟨x, h, fun e => hx (smul_right_injective _ (by norm_num : (3 / 10 : ℝ) ≠ 0) e)⟩

/-- Its energy. -/
theorem gentle_energy : ∫ x in {x : Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, ‖gentle x‖ ^ 2 = 27 / 200 := by
  have h : ∀ x, ‖gentle x‖ ^ 2 = 9 / 100 * ‖waves x‖ ^ 2 := fun x => by
    rw [gentle, norm_smul, mul_pow]
    norm_num
  have e := waves_energy
  simp only [box] at e
  simp only [h, integral_const_mul, e]
  norm_num

/-- **The room.** The left side of the inequality of `space_certificate`, with `G = 19/10`, `H = 12`, `R = 1/3`,
`T = 7/100` and `ν = 1`, is below 1. The theorem allows 16. -/
theorem gentle_room : Real.exp ((4 * (19 / 10) + 2 * 12 + 1) * (7 / 100)) *
    (size (fun x => gentle x - approx (3 / 10) x 0) + 3 * (1 / 3) / 1 * (7 / 100)) < 1 := by
  have h1 : size (fun x => gentle x - approx (3 / 10) x 0) = 0 := by simp [gentle, approx, left_zero, size]
  have h2 : Real.exp ((4 * (19 / 10) + 2 * 12 + 1) * (7 / 100)) ≤ Real.exp (5 / 2) := Real.exp_le_exp.2 (by norm_num)
  have h3 : Real.exp (5 / 2) ≤ 14 := by
    refine (sq_le_sq₀ (Real.exp_pos _).le (by norm_num)).1 ?_
    rw [← Real.exp_natCast_mul, show ((2 : ℕ) : ℝ) * (5 / 2) = (5 : ℕ) * 1 by norm_num, Real.exp_natCast_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 5).trans (by norm_num)
  rw [h1]
  linarith

/-- **The trusted theorem at work.** With viscosity 1, the start `(3/10) (sin 2πx₁, sin 2πx₂, sin 2πx₀)` has a smooth
periodic solution for all times, by `ClayNavierStokes.space_certificate` with explicit fractions. This start was in
reach before: see the top of this file. -/
theorem gentle_global : ∃ v p, NavierStokesExistenceAndSmoothnessPeriodic 1 gentle 0 v p := by
  have hp := Real.pi_pos
  have hp2 : Real.pi ^ 2 ≤ 9.9225 := by nlinarith [Real.pi_lt_d2]
  have hl : ∀ t ∈ Icc (0 : ℝ) (7 / 100), 3 / 10 * left t ≤ 3 / 10 := fun t ht => by linarith [left_le ht.1]
  have hl0 : ∀ t, 0 ≤ 3 / 10 * left t := fun t => by linarith [left_pos t]
  refine space_certificate (T := 7 / 100) (w := approx (3 / 10)) (q := fun _ _ => 0) (G := 19 / 10) (H := 12)
    (R := 1 / 3) one_pos gentle_ok (approx_isApprox _ _)
    (fun t ht x => (first_le (by norm_num) t x).trans ?_) (fun t ht x => (second_le (by norm_num) t x).trans ?_)
    (fun t ht => (residual_le _ (by norm_num) ht).trans ?_) (gentle_room.trans (by norm_num)) ?_
  · have := mul_le_mul_of_nonneg_left (hl t ht) (by positivity : 0 ≤ 2 * Real.pi)
    linarith [Real.pi_lt_d2]
  · have := mul_le_mul_of_nonneg_left (hl t ht) (by positivity : 0 ≤ 4 * Real.pi ^ 2)
    linarith
  · have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hl0 t) (hl t ht) 4) (by positivity : 0 ≤ 4 * Real.pi ^ 2)
    linarith
  · rw [gentle_energy]
    norm_num

end LeanBoard.Certificate.Example
