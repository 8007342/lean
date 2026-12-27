import LeanBoard.Defs.Curl
import LeanBoard.Defs.PeriodicSolutionOn
import LeanBoard.HeightIndep.Global

/-!
# `D6`: two exact flows in space that are the same at every height, rise and fall, and change

* The drifting corkscrew `e₁ + e^(-4π²νt) (sin 2π(y - t), 0, cos 2π(y - t))` is an exact solution for every viscosity
  `ν ≥ 0`. It changes in time for `ν = 0` too, because it is carried along.
* The stretched flow `(sin 2πy, 0, sin 2π(x - t sin 2πy))` is an exact solution for `ν = 0`. Layers slide over each
  other and pull the pattern of the vertical speed apart. Its spin grows without a bound as time goes on. So a bound
  for the spin on `[0, T]`, as the plan needs it, must depend on `T`.

The theorems of `D1` to `D5` are applied to these flows below, so their conditions can be met. The first section says
what the definitions mean: a flow is height-independent exactly if it is a function of the first two coordinates, and
then it is given back by its horizontal and vertical parts.
-/

open Set MeasureTheory ClayNavierStokes LeanBoard.NS3D LeanBoard.BKM
open scoped ContDiff Laplacian

namespace LeanBoard.HeightIndep.Test

/-! ### What the definitions mean -/

/-- Height-independent means: a function of the first two coordinates. -/
theorem heightIndep_iff {F : Type*} {u : Space 3 → F} :
    IsHeightIndep u ↔ ∃ g : Space 2 → F, ∀ x, u x = g !₂[x 0, x 1] := by
  constructor
  · intro h
    exact ⟨fun y => u (lift2L y), fun x => (h.eq_lift2L_proj2L x).symm⟩
  · rintro ⟨g, hg⟩ x h
    rw [hg, hg]
    simp

/-- The height itself is not height-independent: coordinate 2 is the one that counts, and 0 and 1 are free. -/
example : ¬ IsHeightIndep (fun x : Space 3 => x 2) ∧ IsHeightIndep (fun x : Space 3 => x 0) ∧
    IsHeightIndep fun x : Space 3 => x 1 :=
  ⟨fun h => by simpa using h 0 1, fun x h => by simp, fun x h => by simp⟩

/-- The condition as the statement on the board writes it: points with the same first two coordinates have the same
velocity. -/
theorem same_height_iff (u₀ : Space 3 → Space 3) :
    (∀ (x : Space 3) (h : ℝ), u₀ (x + h • EuclideanSpace.single 2 1) = u₀ x) ↔
      ∀ x y : Space 3, x 0 = y 0 → x 1 = y 1 → u₀ x = u₀ y := by
  constructor
  · intro h x y h0 h1
    rw [← h x (y 2 - x 2)]
    congr 1
    ext i
    fin_cases i <;> simp [h0, h1]
  · exact fun h x s => h _ _ (by simp) (by simp)

/-- That `h` is any real number matters. For `h = 1` every periodic flow would pass, and this one is not the same at
every height. -/
example : IsOnePeriodic (fun x : Space 3 => Real.sin (2 * Real.pi * x 2)) ∧
    ¬ IsHeightIndep fun x : Space 3 => Real.sin (2 * Real.pi * x 2) := by
  refine ⟨fun x i => by fin_cases i <;> simp [mul_add], fun h => ?_⟩
  have h1 := h 0 (1 / 4)
  have h2 : Real.sin (2 * Real.pi * 4⁻¹) = 1 := by
    rw [show 2 * Real.pi * 4⁻¹ = Real.pi / 2 by ring, Real.sin_pi_div_two]
  simp [h2] at h1

/-- For smooth fields it is the same as: no change in the third direction. -/
theorem heightIndep_iff_D {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : Space 3 → F}
    (hu : ContDiff ℝ ∞ u) : IsHeightIndep u ↔ ∀ x, D 2 u x = 0 := by
  refine ⟨D2_eq_zero_of_heightIndep hu, fun h x s => ?_⟩
  have hd : ∀ r : ℝ, HasDerivAt (fun r : ℝ => u (x + r • EuclideanSpace.single 2 1)) 0 r := fun r => by
    have h1 := ((hasDerivAt_id r).smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).const_add x
    rw [one_smul] at h1
    have h2 := HasFDerivAt.comp_hasDerivAt (l := u) r (hu.differentiable (by simp) _).hasFDerivAt h1
    rwa [show fderiv ℝ u _ (EuclideanSpace.single 2 1) = 0 from h _] at h2
  have h3 := is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt) (fun r => (hd r).deriv) s 0
  simpa using h3

/-- A height-independent flow is given back by its horizontal and its vertical part. -/
theorem parts {v : Space 3 → ℝ → Space 3} {t : ℝ} (h : IsHeightIndep (v · t)) (x : Space 3) :
    v x t = !₂[horizVel v !₂[x 0, x 1] t 0, horizVel v !₂[x 0, x 1] t 1, vertVel v !₂[x 0, x 1] t] := by
  have e : v (lift2L !₂[x 0, x 1]) t = v x t := h.eq_lift2L_proj2L x
  ext i
  fin_cases i
  · have := congrArg (fun w : Space 3 => w 0) e.symm
    exact this
  · have := congrArg (fun w : Space 3 => w 1) e.symm
    exact this
  · have := congrArg (fun w : Space 3 => w 2) e.symm
    exact this

/-! ### Exact solutions without pressure, from their components -/

private lemma slice {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {v : Space n → ℝ → F}
    (hv : ContDiff ℝ ∞ fun z : Space n × ℝ => v z.1 z.2) (t : ℝ) : ContDiff ℝ ∞ (v · t) :=
  ContDiff.comp (g := fun z : Space n × ℝ => v z.1 z.2) (f := fun x : Space n => (x, t)) hv
    (contDiff_id.prodMk contDiff_const)

private lemma solution_of_components {nu : ℝ} {J : Set ℝ} (hJ : UniqueDiffOn ℝ J) {v : Space 3 → ℝ → Space 3}
    (hv : ContDiff ℝ ∞ fun z : Space 3 × ℝ => v z.1 z.2) (hper : ∀ t, IsOnePeriodic (v · t))
    (hdiv : ∀ t x, ∑ i, D i (fun y => v y t i) x = 0)
    (heq : ∀ x t i, deriv (fun s => v x s i) t + ∑ j, v x t j * D j (fun y => v y t i) x =
      nu * ∑ j, D j (D j fun y => v y t i) x) :
    PeriodicSolutionOn J nu (v · 0) v fun _ _ => 0 where
  navier_stokes x t ht := by
    have hs := slice hv t
    have ht' : DifferentiableAt ℝ (v x ·) t :=
      (hv.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) t
    have h4 : gradient (fun _ : Space 3 => (0 : ℝ)) x = 0 := by simp [gradient]
    rw [ht'.hasDerivAt.hasDerivWithinAt.derivWithin (hJ t ht), h4, sub_zero, fderiv_eq_sum, laplacian_eq hs]
    ext i
    have h1 : deriv (v x ·) t i = deriv (fun s => v x s i) t :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t ht'.hasDerivAt).deriv.symm
    have h := heq x t i
    simp only [PiLp.add_apply, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul, h1]
    rw [← sub_eq_zero] at h ⊢
    rw [← h]
    congr 1
    · congr 1
      exact Finset.sum_congr rfl fun j _ => by rw [D_apply hs]
    · congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← D_apply (D_contDiff hs j), show (fun y => D j (v · t) y i) = D j fun y => v y t i from
        funext fun y => (D_apply hs j i y).symm]
  div_free x t _ := by
    have hs := slice hv t
    rw [divergence_eq, ← hdiv t x]
    exact Finset.sum_congr rfl fun i _ => (D_apply hs i i x).symm
  initial_condition _ := rfl
  velocity_smooth := hv.contDiffOn
  pressure_smooth := contDiffOn_const
  isOnePeriodic_velocity t _ := hper t
  isOnePeriodic_pressure _ _ _ _ := rfl

private lemma nsOn_of_solution {J : Set ℝ} {nu : ℝ} {u₀ : Space 3 → Space 3} {v : Space 3 → ℝ → Space 3}
    {p : Space 3 → ℝ → ℝ} (h : PeriodicSolutionOn J nu u₀ v p) : NSOn nu J v p := fun t ht =>
  ⟨fun x => h.navier_stokes x t ht, fun x => h.div_free x t ht, fun x => h.velocity_smooth (x, t) ⟨mem_univ _, ht⟩,
    fun x => h.pressure_smooth (x, t) ⟨mem_univ _, ht⟩, h.isOnePeriodic_velocity t ht, h.isOnePeriodic_pressure t ht⟩

private lemma coord (j : Fin 3) (x : Space 3) :
    HasFDerivAt (fun x : Space 3 => x j) (EuclideanSpace.proj j : Space 3 →L[ℝ] ℝ) x :=
  (EuclideanSpace.proj j : Space 3 →L[ℝ] ℝ).hasFDerivAt

/-! ### The drifting corkscrew, for every viscosity -/

/-- The factor `e^(-4π²νt)`. -/
noncomputable def fade (nu t : ℝ) : ℝ := Real.exp (-(4 * Real.pi ^ 2 * nu) * t)

/-- A corkscrew that is carried in the second direction with speed 1 and slowed by friction. Coordinate 2 is the
height. -/
noncomputable def drift (nu : ℝ) (x : Space 3) (t : ℝ) : Space 3 :=
  !₂[fade nu t * Real.sin (2 * Real.pi * (x 1 - t)), 1, fade nu t * Real.cos (2 * Real.pi * (x 1 - t))]

private lemma D_sin (c t : ℝ) (j : Fin 3) : D j (fun y : Space 3 => c * Real.sin (2 * Real.pi * (y 1 - t))) =
    fun x => (if 1 = j then c * (2 * Real.pi) else 0) * Real.cos (2 * Real.pi * (x 1 - t)) := funext fun x => by
  rw [D, ((((coord 1 x).sub_const t).const_mul (2 * Real.pi)).sin.const_mul c).fderiv]
  simp
  split_ifs <;> ring

private lemma D_cos (c t : ℝ) (j : Fin 3) : D j (fun y : Space 3 => c * Real.cos (2 * Real.pi * (y 1 - t))) =
    fun x => (if 1 = j then -(c * (2 * Real.pi)) else 0) * Real.sin (2 * Real.pi * (x 1 - t)) := funext fun x => by
  rw [D, ((((coord 1 x).sub_const t).const_mul (2 * Real.pi)).cos.const_mul c).fderiv]
  simp
  split_ifs <;> ring

private lemma D_const (c : ℝ) (j : Fin 3) : D j (fun _ : Space 3 => c) = fun _ => 0 := funext fun x => by simp [D]

private lemma drift_smooth (nu : ℝ) : ContDiff ℝ ∞ fun z : Space 3 × ℝ => drift nu z.1 z.2 :=
  contDiff_euclidean.2 fun i => by fin_cases i <;> simp [drift, fade] <;> fun_prop

private lemma fade_deriv (nu t : ℝ) : HasDerivAt (fade nu) (fade nu t * -(4 * Real.pi ^ 2 * nu)) t := by
  have h : HasDerivAt (fun s => Real.exp (-(4 * Real.pi ^ 2 * nu) * s)) (Real.exp (-(4 * Real.pi ^ 2 * nu) * t) *
      -(4 * Real.pi ^ 2 * nu)) t := by simpa using ((hasDerivAt_id t).const_mul (-(4 * Real.pi ^ 2 * nu))).exp
  exact h

private lemma angle_deriv (a t : ℝ) : HasDerivAt (fun s => 2 * Real.pi * (a - s)) (-(2 * Real.pi)) t := by
  simpa using ((hasDerivAt_id t).const_sub a).const_mul (2 * Real.pi)

/-- It is an exact solution with pressure 0, for every viscosity, on every set of times with unique derivatives. -/
theorem drift_solution (nu : ℝ) {J : Set ℝ} (hJ : UniqueDiffOn ℝ J) :
    PeriodicSolutionOn J nu (drift nu · 0) (drift nu) fun _ _ => 0 := by
  refine solution_of_components hJ (drift_smooth nu) (fun t x i => ?_) (fun t x => ?_) fun x t i => ?_
  · have h : 2 * Real.pi * (x 1 + 1 - t) = 2 * Real.pi * (x 1 - t) + 2 * Real.pi := by ring
    fin_cases i <;> simp [drift, h]
  · rw [Fin.sum_univ_three]
    change D 0 (fun y : Space 3 => fade nu t * Real.sin (2 * Real.pi * (y 1 - t))) x + D 1 (fun _ => (1 : ℝ)) x +
      D 2 (fun y : Space 3 => fade nu t * Real.cos (2 * Real.pi * (y 1 - t))) x = 0
    simp [D_sin, D_cos, D_const]
  · rw [Fin.sum_univ_three, Fin.sum_univ_three]
    fin_cases i
    · change deriv (fun s => fade nu s * Real.sin (2 * Real.pi * (x 1 - s))) t +
        (_ * D 0 (fun y : Space 3 => fade nu t * Real.sin (2 * Real.pi * (y 1 - t))) x +
          1 * D 1 (fun y : Space 3 => fade nu t * Real.sin (2 * Real.pi * (y 1 - t))) x +
          _ * D 2 (fun y : Space 3 => fade nu t * Real.sin (2 * Real.pi * (y 1 - t))) x) =
        nu * (D 0 (D 0 fun y : Space 3 => fade nu t * Real.sin (2 * Real.pi * (y 1 - t))) x +
          D 1 (D 1 fun y : Space 3 => fade nu t * Real.sin (2 * Real.pi * (y 1 - t))) x +
          D 2 (D 2 fun y : Space 3 => fade nu t * Real.sin (2 * Real.pi * (y 1 - t))) x)
      have h := ((fade_deriv nu t).mul (angle_deriv (x 1) t).sin).deriv
      rw [show deriv (fun s => fade nu s * Real.sin (2 * Real.pi * (x 1 - s))) t = _ from h]
      simp only [D_sin, D_cos]
      simp
      ring
    · change deriv (fun _ => (1 : ℝ)) t + (_ * D 0 (fun _ : Space 3 => (1 : ℝ)) x +
        _ * D 1 (fun _ : Space 3 => (1 : ℝ)) x + _ * D 2 (fun _ : Space 3 => (1 : ℝ)) x) =
        nu * (D 0 (D 0 fun _ : Space 3 => (1 : ℝ)) x + D 1 (D 1 fun _ : Space 3 => (1 : ℝ)) x +
          D 2 (D 2 fun _ : Space 3 => (1 : ℝ)) x)
      simp [D_const]
    · change deriv (fun s => fade nu s * Real.cos (2 * Real.pi * (x 1 - s))) t +
        (_ * D 0 (fun y : Space 3 => fade nu t * Real.cos (2 * Real.pi * (y 1 - t))) x +
          1 * D 1 (fun y : Space 3 => fade nu t * Real.cos (2 * Real.pi * (y 1 - t))) x +
          _ * D 2 (fun y : Space 3 => fade nu t * Real.cos (2 * Real.pi * (y 1 - t))) x) =
        nu * (D 0 (D 0 fun y : Space 3 => fade nu t * Real.cos (2 * Real.pi * (y 1 - t))) x +
          D 1 (D 1 fun y : Space 3 => fade nu t * Real.cos (2 * Real.pi * (y 1 - t))) x +
          D 2 (D 2 fun y : Space 3 => fade nu t * Real.cos (2 * Real.pi * (y 1 - t))) x)
      have h := ((fade_deriv nu t).mul (angle_deriv (x 1) t).cos).deriv
      rw [show deriv (fun s => fade nu s * Real.cos (2 * Real.pi * (x 1 - s))) t = _ from h]
      simp only [D_sin, D_cos]
      simp
      ring

/-- It is the same at every height, at every time. -/
theorem drift_heightIndep (nu t : ℝ) : IsHeightIndep (drift nu · t) := fun x h => by simp [drift]

/-- Its start meets the conditions of the planned theorem. -/
theorem drift_ok (nu : ℝ) : InitialVelocityConditionPeriodic (drift nu · 0) where
  div_free x := (drift_solution nu (uniqueDiffOn_Ici 0)).div_free x 0 self_mem_Ici
  smooth := slice (drift_smooth nu) 0
  isOnePeriodic := (drift_solution nu (uniqueDiffOn_Ici 0)).isOnePeriodic_velocity 0 self_mem_Ici

private lemma early {S : ℝ} (hS : 0 < S) : ∃ t ∈ Icc 0 S, 0 < Real.sin (2 * Real.pi * t) := by
  refine ⟨min S (1 / 4), ⟨le_min hS.le (by norm_num), min_le_left _ _⟩, ?_⟩
  have h0 : 0 < min S (1 / 4) := lt_min hS (by norm_num)
  have h1 : min S (1 / 4) ≤ 1 / 4 := min_le_right _ _
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])

/-- **It really changes and really rises and falls**, for every viscosity, 0 included. -/
theorem drift_changes (nu : ℝ) {S : ℝ} (hS : 0 < S) :
    (∃ t ∈ Icc 0 S, ∃ x, drift nu x t ≠ drift nu x 0) ∧ ∀ t, ∃ x, drift nu x t 2 ≠ 0 := by
  constructor
  · obtain ⟨t, ht, hs⟩ := early hS
    refine ⟨t, ht, 0, fun h => ?_⟩
    have h0 := congrArg (fun w : Space 3 => w 0) h
    have hf : fade nu t ≠ 0 := (Real.exp_pos _).ne'
    simp [drift, hf] at h0
    exact hs.ne' h0
  · refine fun t => ⟨EuclideanSpace.single 1 t, ?_⟩
    have hf : fade nu t ≠ 0 := (Real.exp_pos _).ne'
    simp [drift, hf]

/-- `D1` applies to it: for the velocity and for the pressure. -/
example {nu S : ℝ} (hnu : 0 ≤ nu) (hS : 0 < S) : (∀ t ∈ Icc 0 S, IsHeightIndep (drift nu · t)) ∧
    ∀ t ∈ Icc 0 S, IsHeightIndep fun _ : Space 3 => (0 : ℝ) :=
  have h := nsOn_of_solution (drift_solution nu (uniqueDiffOn_Icc hS))
  ⟨velocity_height_indep hnu hS h (drift_heightIndep nu 0), pressure_height_indep hnu hS h (drift_heightIndep nu 0)⟩

/-- Its horizontal and its vertical part, written out. -/
theorem drift_parts (nu t : ℝ) (y : Space 2) :
    horizVel (drift nu) y t = !₂[fade nu t * Real.sin (2 * Real.pi * (y 1 - t)), 1] ∧
      vertVel (drift nu) y t = fade nu t * Real.cos (2 * Real.pi * (y 1 - t)) := by
  refine ⟨?_, rfl⟩
  ext i
  fin_cases i <;> rfl

/-- `D2` applies to it: the horizontal part solves the equations of the plane, and the vertical part is carried by it.
-/
theorem drift_D2 {nu S : ℝ} (hnu : 0 ≤ nu) (hS : 0 < S) :
    NSOn nu (Icc 0 S) (horizVel (drift nu)) (horizPres fun _ _ => 0) ∧ ∀ t ∈ Icc 0 S, ∀ y : Space 2,
      derivWithin (vertVel (drift nu) y ·) (Icc 0 S) t +
        fderiv ℝ (vertVel (drift nu) · t) y (horizVel (drift nu) y t) = nu * Δ (vertVel (drift nu) · t) y :=
  have h := nsOn_of_solution (drift_solution nu (uniqueDiffOn_Icc hS))
  ⟨horizVel_nsOn hnu hS h (drift_heightIndep nu 0), vertVel_pde hnu hS h (drift_heightIndep nu 0)⟩

private lemma lift_smooth : ContDiff ℝ ∞ fun z : Space 2 × ℝ => ((lift2L z.1, z.2) : Space 3 × ℝ) :=
  (lift2L.contDiff.comp contDiff_fst).prodMk contDiff_snd

private lemma vertVel_smooth {v : Space 3 → ℝ → Space 3} (hv : ContDiff ℝ ∞ fun z : Space 3 × ℝ => v z.1 z.2) :
    ContDiff ℝ ∞ fun z : Space 2 × ℝ => vertVel v z.1 z.2 :=
  (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp (hv.comp lift_smooth)

private lemma horizVel_smooth {v : Space 3 → ℝ → Space 3} (hv : ContDiff ℝ ∞ fun z : Space 3 × ℝ => v z.1 z.2) :
    ContDiff ℝ ∞ fun z : Space 2 × ℝ => horizVel v z.1 z.2 :=
  proj2L.contDiff.comp (hv.comp lift_smooth)

/-- `D2c` and `D3b` apply together to every smooth solution of this kind, so to it: the steepness of the vertical part
has a bound on `[0, S]`. -/
theorem steepness_bound {nu S : ℝ} (hnu : 0 ≤ nu) (hS : 0 < S) {v : Space 3 → ℝ → Space 3}
    (hv : ContDiff ℝ ∞ fun z : Space 3 × ℝ => v z.1 z.2) (h : NSOn nu (Icc 0 S) v fun _ _ => 0)
    (hok : InitialVelocityConditionPeriodic (v · 0)) (hhi : IsHeightIndep (v · 0)) {B : ℝ} (hB : 0 ≤ B)
    (hB0 : ∀ y, D2 0 (vertVel v · 0) y ^ 2 + D2 1 (vertVel v · 0) y ^ 2 ≤ B) :
    ∃ M : ℝ, ∀ t ∈ Icc 0 S, ∀ y,
      D2 0 (vertVel v · t) y ^ 2 + D2 1 (vertVel v · t) y ^ 2 ≤ Real.exp (2 * M * t) * B := by
  obtain ⟨M, _, -, -, hM⟩ := horizVel_uniform_bounds hnu hS hok hhi
  refine ⟨M, vertical_grad_bound hnu hS hB (horizVel_smooth hv).contDiffOn (vertVel_smooth hv).contDiffOn
    (fun t ht y i => ?_) (hM S hS le_rfl v _ h fun _ => rfl).1 hB0 (vertVel_pde hnu hS h hhi)⟩
  simp only [vertVel, map_add, lift2L_single]
  exact congrArg (fun w : Space 3 => w 2) ((h t ht).per_v (lift2L y) i.castSucc)

/-- `D3a` applies to `1 +` the vertical part, which is not negative: it stays at most 2. -/
example {nu S : ℝ} (hnu : 0 ≤ nu) (hS : 0 < S) : ∀ t ∈ Icc 0 S, ∀ y, 1 + vertVel (drift nu) y t ≤ 2 := by
  have hw := vertVel_smooth (drift_smooth nu)
  have hf : ∀ t ∈ Icc 0 S, 0 < fade nu t ∧ fade nu t ≤ 1 := fun t ht => ⟨Real.exp_pos _, Real.exp_le_one_iff.2 (by
    have : 0 ≤ 4 * Real.pi ^ 2 * nu * t := mul_nonneg (by positivity) ht.1
    linarith)⟩
  have h := parabolic_max_principle_torus2 (lam := 0) (B := 2) (F := fun y t => 1 + vertVel (drift nu) y t)
    (U := horizVel (drift nu)) hnu hS (by norm_num) (contDiff_const.add hw).contDiffOn (fun t ht y i => ?_)
    (fun t ht y => ?_) (fun y => ?_) fun t ht y => ?_
  · simpa using h
  · have := (drift_solution nu (uniqueDiffOn_Icc hS)).isOnePeriodic_velocity t ht (lift2L y) i.castSucc
    simp only [vertVel, map_add, lift2L_single]
    exact congrArg (fun w : Space 3 => 1 + w 2) this
  · obtain ⟨h0, h1⟩ := hf t ht
    have := Real.neg_one_le_cos (2 * Real.pi * (y 1 - t))
    simp only [(drift_parts nu t y).2]
    nlinarith
  · have := Real.cos_le_one (2 * Real.pi * (y 1 - 0))
    simp only [(drift_parts nu 0 y).2, fade, mul_zero, Real.exp_zero, one_mul]
    linarith
  · have hs : ContDiff ℝ ∞ (vertVel (drift nu) · t) := slice hw t
    have e := (drift_D2 hnu hS).2 t (Ioo_subset_Icc_self ht) y
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)] at e
    have e1 : deriv (fun s => 1 + vertVel (drift nu) y s) t = deriv (vertVel (drift nu) y ·) t := deriv_const_add _
    have e2 : fderiv ℝ (fun z => 1 + vertVel (drift nu) z t) y = fderiv ℝ (vertVel (drift nu) · t) y :=
      fderiv_const_add _
    have e3 : Δ (fun z => 1 + vertVel (drift nu) z t) y = Δ (vertVel (drift nu) · t) y := by
      rw [laplacian_eq hs, laplacian_eq (contDiff_const.add hs)]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : D i (fun z => 1 + vertVel (drift nu) z t) = D i (vertVel (drift nu) · t) := funext fun z => by
        rw [D, D, fderiv_const_add]
      rw [h1]
    simp only [e1, e2, e3]
    linarith

/-- The conclusion of the planned theorem holds for this start, without the theorem: a solution for all times. -/
theorem drift_global (nu : ℝ) :
    NavierStokesExistenceAndSmoothnessPeriodic nu (drift nu · 0) 0 (drift nu) fun _ _ => 0 :=
  periodicSolutionOn_Ici.1 (drift_solution nu (uniqueDiffOn_Ici 0))

/-- So the solution of the final theorem is this flow: no other one starts from here. -/
theorem global_is_drift {nu : ℝ} (hnu : 0 ≤ nu) : ∃ v p,
    NavierStokesExistenceAndSmoothnessPeriodic nu (drift nu · 0) 0 v p ∧ ∀ t ≥ 0, ∀ x, v x t = drift nu x t := by
  obtain ⟨v, p, h⟩ := ns3d_height_independent_global hnu (drift_ok nu) (drift_heightIndep nu 0)
  refine ⟨v, p, h, fun t ht x => ?_⟩
  have hS : 0 < t + 1 := by linarith [show 0 ≤ t from ht]
  have hJ := uniqueDiffOn_Icc hS
  exact ((nsOn_of_solution (periodicSolutionOn_Ici.2 h)).mono hJ Icc_subset_Ici_self).unique hnu hS
    (nsOn_of_solution (drift_solution nu hJ)) h.initial_condition t ⟨ht, by linarith⟩ x

/-! ### The stretched flow, without friction -/

/-- Layers slide in the first direction and pull the pattern of the vertical speed apart. -/
noncomputable def stretch (x : Space 3) (t : ℝ) : Space 3 :=
  !₂[Real.sin (2 * Real.pi * x 1), 0, Real.sin (2 * Real.pi * (x 0 - t * Real.sin (2 * Real.pi * x 1)))]

private lemma stretch_smooth : ContDiff ℝ ∞ fun z : Space 3 × ℝ => stretch z.1 z.2 :=
  contDiff_euclidean.2 fun i => by fin_cases i <;> simp [stretch] <;> fun_prop

private lemma D_layer (j : Fin 3) (x : Space 3) : D j (fun y : Space 3 => Real.sin (2 * Real.pi * y 1)) x =
    if 1 = j then Real.cos (2 * Real.pi * x 1) * (2 * Real.pi) else 0 := by
  rw [D, ((coord 1 x).const_mul (2 * Real.pi)).sin.fderiv]
  simp

private lemma D_height (t : ℝ) (j : Fin 3) (x : Space 3) :
    D j (fun y : Space 3 => Real.sin (2 * Real.pi * (y 0 - t * Real.sin (2 * Real.pi * y 1)))) x =
      Real.cos (2 * Real.pi * (x 0 - t * Real.sin (2 * Real.pi * x 1))) * (2 * Real.pi *
        ((if 0 = j then 1 else 0) - t * (if 1 = j then Real.cos (2 * Real.pi * x 1) * (2 * Real.pi) else 0))) := by
  have h := (((coord 0 x).sub (((coord 1 x).const_mul (2 * Real.pi)).sin.const_mul t)).const_mul (2 * Real.pi)).sin
  refine (congrArg (fun A => A (EuclideanSpace.single j 1)) h.fderiv).trans ?_
  simp

/-- It is an exact solution with pressure 0 and viscosity 0. -/
theorem stretch_solution {J : Set ℝ} (hJ : UniqueDiffOn ℝ J) :
    PeriodicSolutionOn J 0 (stretch · 0) stretch fun _ _ => 0 := by
  refine solution_of_components hJ stretch_smooth (fun t x i => ?_) (fun t x => ?_) fun x t i => ?_
  · have h : ∀ c, 2 * Real.pi * (x 0 + 1 - c) = 2 * Real.pi * (x 0 - c) + 2 * Real.pi := fun c => by ring
    fin_cases i <;> simp [stretch, mul_add, h]
  · rw [Fin.sum_univ_three]
    change D 0 (fun y : Space 3 => Real.sin (2 * Real.pi * y 1)) x + D 1 (fun _ => (0 : ℝ)) x +
      D 2 (fun y : Space 3 => Real.sin (2 * Real.pi * (y 0 - t * Real.sin (2 * Real.pi * y 1)))) x = 0
    simp [D_layer, D_height, D_const]
  · rw [Fin.sum_univ_three, zero_mul]
    fin_cases i
    · change deriv (fun _ => Real.sin (2 * Real.pi * x 1)) t +
        (_ * D 0 (fun y : Space 3 => Real.sin (2 * Real.pi * y 1)) x +
          0 * D 1 (fun y : Space 3 => Real.sin (2 * Real.pi * y 1)) x +
          _ * D 2 (fun y : Space 3 => Real.sin (2 * Real.pi * y 1)) x) = 0
      simp [D_layer]
    · change deriv (fun _ => (0 : ℝ)) t + (_ * D 0 (fun _ : Space 3 => (0 : ℝ)) x +
        _ * D 1 (fun _ : Space 3 => (0 : ℝ)) x + _ * D 2 (fun _ : Space 3 => (0 : ℝ)) x) = 0
      simp [D_const]
    · change deriv (fun s => Real.sin (2 * Real.pi * (x 0 - s * Real.sin (2 * Real.pi * x 1)))) t +
        (Real.sin (2 * Real.pi * x 1) *
            D 0 (fun y : Space 3 => Real.sin (2 * Real.pi * (y 0 - t * Real.sin (2 * Real.pi * y 1)))) x +
          0 * D 1 (fun y : Space 3 => Real.sin (2 * Real.pi * (y 0 - t * Real.sin (2 * Real.pi * y 1)))) x +
          _ * D 2 (fun y : Space 3 => Real.sin (2 * Real.pi * (y 0 - t * Real.sin (2 * Real.pi * y 1)))) x) = 0
      have h := ((((hasDerivAt_id t).mul_const (Real.sin (2 * Real.pi * x 1))).const_sub (x 0)).const_mul
        (2 * Real.pi)).sin
      rw [show deriv (fun s => Real.sin (2 * Real.pi * (x 0 - s * Real.sin (2 * Real.pi * x 1)))) t = _ from h.deriv]
      simp [D_height]
      ring

/-- It is the same at every height. -/
theorem stretch_heightIndep (t : ℝ) : IsHeightIndep (stretch · t) := fun x h => by simp [stretch]

/-- Its start meets the conditions of the planned theorem. -/
theorem stretch_ok : InitialVelocityConditionPeriodic (stretch · 0) where
  div_free x := (stretch_solution (uniqueDiffOn_Ici 0)).div_free x 0 self_mem_Ici
  smooth := slice stretch_smooth 0
  isOnePeriodic := (stretch_solution (uniqueDiffOn_Ici 0)).isOnePeriodic_velocity 0 self_mem_Ici

/-- It changes: its vertical speed does. -/
theorem stretch_changes {S : ℝ} (hS : 0 < S) : ∃ t ∈ Icc 0 S, ∃ x, stretch x t 2 ≠ stretch x 0 2 := by
  obtain ⟨t, ht, hs⟩ := early hS
  refine ⟨t, ht, EuclideanSpace.single 1 (1 / 4), fun h => ?_⟩
  have h1 : Real.sin (2 * Real.pi * 4⁻¹) = 1 := by
    rw [show 2 * Real.pi * 4⁻¹ = Real.pi / 2 by ring, Real.sin_pi_div_two]
  simp [stretch, h1] at h
  exact hs.ne' h

/-- `D1`, `D2` and `D3` apply to it with viscosity 0. -/
theorem stretch_applies {S : ℝ} (hS : 0 < S) : (∀ t ∈ Icc 0 S, IsHeightIndep (stretch · t)) ∧
    NSOn 0 (Icc 0 S) (horizVel stretch) (horizPres fun _ _ => 0) ∧
    (∀ t ∈ Icc 0 S, ∀ y : Space 2, derivWithin (vertVel stretch y ·) (Icc 0 S) t +
      fderiv ℝ (vertVel stretch · t) y (horizVel stretch y t) = 0 * Δ (vertVel stretch · t) y) :=
  have h := nsOn_of_solution (stretch_solution (uniqueDiffOn_Icc hS))
  ⟨velocity_height_indep le_rfl hS h (stretch_heightIndep 0), horizVel_nsOn le_rfl hS h (stretch_heightIndep 0),
    vertVel_pde le_rfl hS h (stretch_heightIndep 0)⟩

/-- The slopes of its vertical part. -/
theorem stretch_slopes (t : ℝ) (y : Space 2) : D2 0 (vertVel stretch · t) y =
      Real.cos (2 * Real.pi * (y 0 - t * Real.sin (2 * Real.pi * y 1))) * (2 * Real.pi) ∧
    D2 1 (vertVel stretch · t) y = -(Real.cos (2 * Real.pi * (y 0 - t * Real.sin (2 * Real.pi * y 1))) *
      (2 * Real.pi * (t * (Real.cos (2 * Real.pi * y 1) * (2 * Real.pi))))) := by
  let f : Space 3 → ℝ := fun x => Real.sin (2 * Real.pi * (x 0 - t * Real.sin (2 * Real.pi * x 1)))
  have hf : ContDiff ℝ ∞ f := by fun_prop
  have e : ∀ i : Fin 2, D2 i (vertVel stretch · t) y = D i.castSucc f (lift2L y) := fun i =>
    (fderiv_comp_lift2L hf y (EuclideanSpace.single i 1)).trans (by rw [lift2L_single]; rfl)
  have h0 : lift2L y 0 = y 0 := rfl
  have h1 : lift2L y 1 = y 1 := rfl
  constructor
  · rw [e, D_height, h0, h1]
    simp
  · rw [e, D_height, h0, h1]
    simp

/-- `D2c` and `D3b` apply to it. The bound `e^(2Mt) · 4π²` cannot be replaced by one that does not grow: at the origin
the squared slope is `16π⁴t²` or more. -/
theorem stretch_steepness {S : ℝ} (hS : 0 < S) : (∃ M : ℝ, ∀ t ∈ Icc 0 S, ∀ y,
      D2 0 (vertVel stretch · t) y ^ 2 + D2 1 (vertVel stretch · t) y ^ 2 ≤ Real.exp (2 * M * t) * (4 * Real.pi ^ 2)) ∧
    ∀ t, 16 * Real.pi ^ 4 * t ^ 2 ≤ D2 0 (vertVel stretch · t) 0 ^ 2 + D2 1 (vertVel stretch · t) 0 ^ 2 := by
  constructor
  · refine steepness_bound le_rfl hS stretch_smooth (nsOn_of_solution (stretch_solution (uniqueDiffOn_Icc hS)))
      stretch_ok (stretch_heightIndep 0) (by positivity) fun y => ?_
    rw [(stretch_slopes 0 y).1, (stretch_slopes 0 y).2]
    have h := Real.cos_sq_le_one (2 * Real.pi * (y 0 - 0 * Real.sin (2 * Real.pi * y 1)))
    have h2 : 0 ≤ Real.pi ^ 2 := by positivity
    nlinarith
  · intro t
    rw [(stretch_slopes t 0).1, (stretch_slopes t 0).2]
    simp
    nlinarith [sq_nonneg Real.pi]

/-- **Its spin grows without a bound**: at the origin it is at least `4π²t` at the time `t`. So the bound for the spin
of a height-independent flow on `[0, T]` cannot be the same for all `T`. The flow is smooth for all times all the same.
-/
theorem stretch_spin (t : ℝ) (ht : 0 ≤ t) : 4 * Real.pi ^ 2 * t ≤ ‖curl (stretch · t) 0‖ := by
  have hs := slice stretch_smooth t
  have e : curl (stretch · t) 0 0 = -(4 * Real.pi ^ 2 * t) := by
    change D 1 (stretch · t) 0 2 - D 2 (stretch · t) 0 1 = _
    rw [← D_apply hs, ← D_apply hs]
    change D 1 (fun y : Space 3 => Real.sin (2 * Real.pi * (y 0 - t * Real.sin (2 * Real.pi * y 1)))) 0 -
      D 2 (fun _ : Space 3 => (0 : ℝ)) 0 = _
    rw [D_height, D_const]
    simp
    ring
  have h := PiLp.norm_apply_le (curl (stretch · t) 0) 0
  rw [e, norm_neg, Real.norm_of_nonneg (by positivity)] at h
  exact h

end LeanBoard.HeightIndep.Test
