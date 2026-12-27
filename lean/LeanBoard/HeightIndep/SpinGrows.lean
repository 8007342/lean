import LeanBoard.HeightIndep.Test

/-!
# The spin of the stretched flow at every place and time

The flow `stretch` of `Test.lean` is `(sin 2πy, 0, sin 2π(x - t sin 2πy))`, an exact solution without friction.

* `stretch_curl`: its spin, written out.
* `stretch_spin_le`: at the time `t` the spin is nowhere more than `4π²(t + 1)`. With `stretch_spin` the greatest spin
  is between `4π²t` and `4π²(t + 1)`: it grows for ever, but slowly, and it is finite at every time.
* `stretch_speed_le`: the speed is never more than 2. So only the spin grows, not the speed.
* `spin_passes_every_bound`: for every number `M`, the greatest spin is above `M` from some time on.
* `criterion_not_touched`: up to every time `T`, the spin has a bound with a finite integral. That is the condition of
  the criterion of Beale, Kato and Majda for going on. So this growth is not the growth of a breakdown.
-/

open Set MeasureTheory ClayNavierStokes LeanBoard.NS3D LeanBoard.BKM
open scoped ContDiff

namespace LeanBoard.HeightIndep.Test

private lemma coord' (j : Fin 3) (x : Space 3) :
    HasFDerivAt (fun x : Space 3 => x j) (EuclideanSpace.proj j : Space 3 →L[ℝ] ℝ) x :=
  (EuclideanSpace.proj j : Space 3 →L[ℝ] ℝ).hasFDerivAt

private lemma stretch_slice (t : ℝ) : ContDiff ℝ ∞ (stretch · t) :=
  contDiff_euclidean.2 fun i => by fin_cases i <;> simp [stretch] <;> fun_prop

private lemma layer_D (j : Fin 3) (x : Space 3) : D j (fun y : Space 3 => Real.sin (2 * Real.pi * y 1)) x =
    if 1 = j then Real.cos (2 * Real.pi * x 1) * (2 * Real.pi) else 0 := by
  rw [D, ((coord' 1 x).const_mul (2 * Real.pi)).sin.fderiv]
  simp

private lemma height_D (t : ℝ) (j : Fin 3) (x : Space 3) :
    D j (fun y : Space 3 => Real.sin (2 * Real.pi * (y 0 - t * Real.sin (2 * Real.pi * y 1)))) x =
      Real.cos (2 * Real.pi * (x 0 - t * Real.sin (2 * Real.pi * x 1))) * (2 * Real.pi *
        ((if 0 = j then 1 else 0) - t * (if 1 = j then Real.cos (2 * Real.pi * x 1) * (2 * Real.pi) else 0))) := by
  have h := (((coord' 0 x).sub (((coord' 1 x).const_mul (2 * Real.pi)).sin.const_mul t)).const_mul (2 * Real.pi)).sin
  refine (congrArg (fun A => A (EuclideanSpace.single j 1)) h.fderiv).trans ?_
  simp

/-- The spin of the stretched flow, written out. Only the first part grows with time. -/
theorem stretch_curl (t : ℝ) (x : Space 3) : curl (stretch · t) x =
    !₂[-(4 * Real.pi ^ 2 * t * (Real.cos (2 * Real.pi * (x 0 - t * Real.sin (2 * Real.pi * x 1))) *
        Real.cos (2 * Real.pi * x 1))),
      -(2 * Real.pi * Real.cos (2 * Real.pi * (x 0 - t * Real.sin (2 * Real.pi * x 1)))),
      -(2 * Real.pi * Real.cos (2 * Real.pi * x 1))] := by
  have hs := stretch_slice t
  have h0 : ∀ j, D j (stretch · t) x 0 = D j (fun y : Space 3 => Real.sin (2 * Real.pi * y 1)) x :=
    fun j => (D_apply hs j 0 x).symm
  have h1 : ∀ j, D j (stretch · t) x 1 = 0 := fun j => by
    rw [← D_apply hs j 1 x]
    change D j (fun _ : Space 3 => (0 : ℝ)) x = 0
    simp [D]
  have h2 : ∀ j, D j (stretch · t) x 2 =
      D j (fun y : Space 3 => Real.sin (2 * Real.pi * (y 0 - t * Real.sin (2 * Real.pi * y 1)))) x :=
    fun j => (D_apply hs j 2 x).symm
  ext i
  fin_cases i
  · change D 1 (stretch · t) x 2 - D 2 (stretch · t) x 1 = -(4 * Real.pi ^ 2 * t * _)
    rw [h2, h1, height_D]
    simp
    ring
  · change D 2 (stretch · t) x 0 - D 0 (stretch · t) x 2 = -(2 * Real.pi * _)
    rw [h0, h2, layer_D, height_D]
    simp
    ring
  · change D 0 (stretch · t) x 1 - D 1 (stretch · t) x 0 = -(2 * Real.pi * _)
    rw [h1, h0, layer_D]
    simp
    ring

/-- **The spin is finite at every time**: at the time `t` it is nowhere more than `4π²(t + 1)`. -/
theorem stretch_spin_le {t : ℝ} (ht : 0 ≤ t) (x : Space 3) : ‖curl (stretch · t) x‖ ≤ 4 * Real.pi ^ 2 * (t + 1) := by
  have hp : 1 ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  rw [stretch_curl, EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity), Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have ha := Real.cos_sq_le_one (2 * Real.pi * (x 0 - t * Real.sin (2 * Real.pi * x 1)))
  have hb := Real.cos_sq_le_one (2 * Real.pi * x 1)
  generalize Real.cos (2 * Real.pi * (x 0 - t * Real.sin (2 * Real.pi * x 1))) = a at *
  generalize Real.cos (2 * Real.pi * x 1) = b at *
  have hab : a ^ 2 * b ^ 2 ≤ 1 := by nlinarith [sq_nonneg a, sq_nonneg b]
  have e1 := mul_le_mul_of_nonneg_left hab (sq_nonneg (4 * Real.pi ^ 2 * t))
  have e2 := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 4 * Real.pi ^ 2)
  have e3 := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 4 * Real.pi ^ 2)
  have e4 : 0 ≤ (Real.pi ^ 2) ^ 2 * t := by positivity
  nlinarith

/-- **The speed does not grow**: it is never more than 2. -/
theorem stretch_speed_le (t : ℝ) (x : Space 3) : ‖stretch x t‖ ≤ 2 := by
  rw [stretch, EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num), Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h1 := Real.sin_sq_le_one (2 * Real.pi * x 1)
  have h2 := Real.sin_sq_le_one (2 * Real.pi * (x 0 - t * Real.sin (2 * Real.pi * x 1)))
  linarith

/-- **Beyond every bound, as time goes on**: for every number `M`, the greatest spin is above `M` from some time on. -/
theorem spin_passes_every_bound (M : ℝ) : ∃ T ≥ 0, ∀ t ≥ T, ∃ x, M < ‖curl (stretch · t) x‖ := by
  have hp : 0 < 4 * Real.pi ^ 2 := by positivity
  refine ⟨(|M| + 1) / (4 * Real.pi ^ 2), by positivity, fun t ht => ⟨0, ?_⟩⟩
  have h0 : 0 ≤ t := le_trans (by positivity) ht
  have h1 := (div_le_iff₀' hp).1 ht
  linarith [stretch_spin t h0, le_abs_self M]

/-- **Not the growth of a breakdown**: up to every time `T`, the spin has a bound with a finite integral. -/
theorem criterion_not_touched (T : ℝ) : ∃ b : ℝ → ℝ, IntegrableOn b (Ico 0 T) ∧
    ∀ t ∈ Ico 0 T, ∀ x, ‖curl (stretch · t) x‖ ≤ b t :=
  ⟨fun t => 4 * Real.pi ^ 2 * (t + 1),
    ((by fun_prop : Continuous fun t : ℝ => 4 * Real.pi ^ 2 * (t + 1)).integrableOn_Icc).mono_set Ico_subset_Icc_self,
    fun _ ht => stretch_spin_le ht.1⟩

end LeanBoard.HeightIndep.Test
