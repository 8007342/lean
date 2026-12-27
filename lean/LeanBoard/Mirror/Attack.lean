import LeanBoard.Defs.Mirror
import LeanBoard.Mirror.Test
import LeanBoard.Decay.NoRhythm
import LeanBoard.HeightIndep.Test

/-!
# Hostile tests for the mirror theorem and for "friction forbids every rhythm"

The flows of `Test.lean` keep their pattern and only fade. So their symmetry is plain without the theorem. Here:

* `mirror_fixes`, `mirror_dim_one`: what the map `mirror` does. It leaves exactly the points with `x_k = 0` in place.
* `trusted_mirror`: the same for the definition in `Defs/Mirror.lean`, which the statement on the board uses.
* `moving_cells`: whirls with a pressure, carried along the wall by a wind. The pattern changes at once, the theorem
  applies, and there is flow across other planes.
* `wall_lets_slide`: on both walls the speed along the wall has no slope across the wall. So the wall does not brake.
* `needs_no_force`, `needs_periodic_pressure`: a force across the wall, or a pressure that does not repeat, breaks the
  symmetry of the fluid at rest.
* `rhythm_without_friction`, `rhythm_with_force`, `rhythm_without_periodic_pressure`: the conditions of
  `no_rhythm_with_friction` are needed.
-/

open Set InnerProductSpace ClayNavierStokes LeanBoard.NS3D
open scoped ContDiff Laplacian

namespace LeanBoard.Mirror.Attack

variable {n : ℕ}

/-! ### The map -/

/-- The mirror leaves exactly the points of the plane `x_k = 0` in place. -/
theorem mirror_fixes (k : Fin n) (x : Space n) : mirror k x = x ↔ x k = 0 := by
  constructor
  · intro h
    have h1 := congrArg (fun w : Space n => w k) h
    simp only [mirror_apply_self] at h1
    linarith
  · intro h
    ext i
    by_cases hi : i = k
    · subst hi
      simp [h]
    · simp [hi]

/-- On a line the mirror is `x ↦ -x`. -/
theorem mirror_dim_one (x : Space 1) : mirror 0 x = -x := by
  ext i
  fin_cases i
  simp

/-- The mirror of `Defs/Mirror.lean` is this mirror. In space it is what one expects, twice the mirror is nothing, and
it leaves exactly the points of the plane in place. -/
theorem trusted_mirror (k : Fin n) (x : Space n) : ClayNavierStokes.mirror k x = mirror k x ∧
    ClayNavierStokes.mirror k (ClayNavierStokes.mirror k x) = x ∧ (ClayNavierStokes.mirror k x = x ↔ x k = 0) ∧
    ∀ a b c : ℝ, ClayNavierStokes.mirror 0 (!₂[a, b, c] : Space 3) = !₂[-a, b, c] := by
  have h : ∀ y : Space n, ClayNavierStokes.mirror k y = mirror k y := fun y => by
    ext i
    rw [mirror_apply]
    rfl
  refine ⟨h x, by rw [h, h, mirror_invol], by rw [h, mirror_fixes], fun a b c => ?_⟩
  ext i
  fin_cases i <;> simp [ClayNavierStokes.mirror]

/-! ### A flow whose pattern changes: whirls carried by a wind -/

private lemma laplacian_shift {u : Space n → Space n} (a c x : Space n) :
    Δ (fun y => u (y - a) + c) x = Δ u (x - a) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  rw [show Δ (fun y => u (y - a) + c) x = _ from congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis _ b) x,
    show Δ u (x - a) = _ from congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis _ b) (x - a)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
  have h : fderiv ℝ (fun y => u (y - a) + c) = fun y => fderiv ℝ u (y - a) := funext fun y => by
    rw [fderiv_add_const, fderiv_comp_sub]
  rw [h, fderiv_comp_sub]

/-- **A steady wind may be added:** seen from a train, the fluid obeys the same equations. -/
theorem with_wind {T nu : ℝ} (hT : 0 < T) (c : Space n) {v : Space n → ℝ → Space n} {p : Space n → ℝ → ℝ}
    (hv : ContDiff ℝ ∞ fun z : Space n × ℝ => v z.1 z.2) (hp : ContDiff ℝ ∞ fun z : Space n × ℝ => p z.1 z.2)
    (h : PeriodicSolutionOn (Icc 0 T) nu (v · 0) v p) :
    PeriodicSolutionOn (Icc 0 T) nu (fun x => v x 0 + c) (fun x t => v (x - t • c) t + c)
      fun x t => p (x - t • c) t := by
  have hm : ContDiff ℝ ∞ fun z : Space n × ℝ => (z.1 - z.2 • c, z.2) := by fun_prop
  refine ⟨fun x t ht => ?_, fun x t ht => ?_, fun x => by simp, ((hv.comp hm).add contDiff_const).contDiffOn,
    (hp.comp hm).contDiffOn, fun t ht x i => ?_, fun t ht x i => ?_⟩
  · set y := x - t • c with hy
    have hL := (hv.differentiable (by simp) (y, t)).hasFDerivAt
    set L := fderiv ℝ (fun z : Space n × ℝ => v z.1 z.2) (y, t)
    have hspace : HasFDerivAt (v · t) (L.comp (ContinuousLinearMap.inl ℝ (Space n) ℝ)) y :=
      HasFDerivAt.comp (g := fun z : Space n × ℝ => v z.1 z.2) y hL (hasFDerivAt_prodMk_left y t)
    have htime : HasDerivAt (v y ·) (L (0, 1)) t :=
      HasFDerivAt.comp_hasDerivAt (l := fun z : Space n × ℝ => v z.1 z.2) t hL
        ((hasDerivAt_const t y).prodMk (hasDerivAt_id t))
    have hpath : HasDerivAt (fun s : ℝ => (x - s • c, s)) (-c, (1 : ℝ)) t := by
      have h1 := ((hasDerivAt_id t).smul_const c).const_sub x
      rw [one_smul] at h1
      exact h1.prodMk (hasDerivAt_id t)
    have hall : HasDerivAt (fun s => v (x - s • c) s + c) (L (-c, 1)) t :=
      (HasFDerivAt.comp_hasDerivAt (l := fun z : Space n × ℝ => v z.1 z.2) (f := fun s : ℝ => (x - s • c, s)) t hL
        hpath).add_const c
    have hu := uniqueDiffOn_Icc hT t ht
    have h0 := h.navier_stokes y t ht
    rw [htime.hasDerivWithinAt.derivWithin hu, hspace.fderiv] at h0
    have hg : gradient (fun z => p (z - t • c) t) x = gradient (p · t) y := by
      rw [gradient, gradient, fderiv_comp_sub (f := (p · t))]
    have hf : fderiv ℝ (fun z => v (z - t • c) t + c) x = fderiv ℝ (v · t) y := by
      rw [fderiv_add_const, fderiv_comp_sub (f := (v · t))]
    rw [hall.hasDerivWithinAt.derivWithin hu, laplacian_shift (u := (v · t)), hg, hf, hspace.fderiv, ← hy, ← h0]
    have e : L (-c, 1) = L (0, 1) - L (c, 0) := by
      rw [← map_sub]
      simp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, map_add, e]
    abel
  · have := h.div_free (x - t • c) t ht
    rw [divergence_eq_sum] at this ⊢
    rwa [fderiv_add_const, fderiv_comp_sub (f := (v · t))]
  · have := h.isOnePeriodic_velocity t ht (x - t • c) i
    simp only [add_sub_right_comm] at this ⊢
    rw [this]
  · have := h.isOnePeriodic_pressure t ht (x - t • c) i
    simp only [add_sub_right_comm] at this ⊢
    exact this

open LeanBoard.Mirror.Test in
/-- The whirls of `Test.lean`, carried in direction 1 by a wind of speed 1. -/
noncomputable def cells (nu : ℝ) (x : Space 2) (t : ℝ) : Space 2 :=
  taylorGreen nu (x - t • EuclideanSpace.single 1 1) t + EuclideanSpace.single 1 1

open LeanBoard.Mirror.Test in
/-- **A flow whose pattern changes.** It solves the equations for every `ν ≥ 0`, with a pressure that is not 0. Nothing
flows through the walls `x₀ = 0` and `x₀ = 1/2`, though the whirls move. On the plane `x₀ = 1/4` there is flow across,
and without friction it is 1 at the time 0 and 0 at the time `1/4` at the same place. -/
theorem moving_cells {nu T : ℝ} (hnu : 0 ≤ nu) (hT : 0 < T) :
    (∃ p, PeriodicSolutionOn (Icc 0 T) nu (cells nu · 0) (cells nu) p) ∧
    (∀ t ∈ Icc 0 T, ∀ x, x 0 = 0 ∨ x 0 = 1 / 2 → cells nu x t 0 = 0) ∧
    cells 0 !₂[1 / 4, 0] 0 0 = 1 ∧ cells 0 !₂[1 / 4, 0] (1 / 4) 0 = 0 := by
  have hv : ContDiff ℝ ∞ fun z : Space 2 × ℝ => taylorGreen nu z.1 z.2 :=
    contDiff_euclidean.2 fun i => by fin_cases i <;> simp [taylorGreen] <;> fun_prop
  have hp : ContDiff ℝ ∞ fun z : Space 2 × ℝ => taylorGreenP nu z.1 z.2 := by
    unfold taylorGreenP
    fun_prop
  have h := with_wind hT (EuclideanSpace.single 1 1 : Space 2) hv hp (taylorGreen_solution nu hT)
  have h' : PeriodicSolutionOn (Icc 0 T) nu (cells nu · 0) (cells nu)
      fun x t => taylorGreenP nu (x - t • EuclideanSpace.single 1 1) t := by
    have e : (cells nu · 0) = fun x => taylorGreen nu x 0 + EuclideanSpace.single 1 1 := by
      funext x
      simp [cells]
    rw [e]
    exact h
  have h4 : 2 * Real.pi * 4⁻¹ = Real.pi / 2 := by ring
  refine ⟨⟨_, h'⟩, (mirror_symmetry_preserved 0 hnu hT h' fun x => ?_).2, ?_, ?_⟩
  · ext i
    fin_cases i <;> simp [cells, taylorGreen]
  · simp [cells, taylorGreen, h4]
  · simp [cells, taylorGreen, h4]

/-! ### The wall lets the fluid slide -/

/-- **The wall does not brake the fluid.** On both walls, the speed along the wall has no slope across the wall. A real
wall, to which the fluid sticks, is another condition. -/
theorem wall_lets_slide (k : Fin n) {nu T : ℝ} (hnu : 0 ≤ nu) (hT : 0 < T) {u₀ : Space n → Space n}
    {v : Space n → ℝ → Space n} {p : Space n → ℝ → ℝ} (hsol : PeriodicSolutionOn (Icc 0 T) nu u₀ v p)
    (hsym : ∀ x, u₀ (mirror k x) = mirror k (u₀ x)) :
    ∀ t ∈ Icc 0 T, ∀ x, x k = 0 ∨ x k = 1 / 2 → ∀ i ≠ k,
      fderiv ℝ (v · t) x (EuclideanSpace.single k 1) i = 0 := by
  intro t ht x hx i hi
  have hs := (mirror_symmetry_preserved k hnu hT hsol hsym).1 t ht
  have hd : Differentiable ℝ (v · t) :=
    (contDiffOn_univ.1 fun y _ => (hsol.velocity_smooth (y, t) ⟨mem_univ _, ht⟩).comp (t := univ ×ˢ Icc 0 T) y
      (contDiff_id.prodMk contDiff_const).contDiffWithinAt fun _ _ => ⟨mem_univ _, ht⟩ :
        ContDiff ℝ ∞ (v · t)).differentiable (by simp)
  have e : (v · t) = fun y => mirror k (v (mirror k y) t) := funext fun y => by rw [hs y, mirror_invol]
  have hm : fderiv ℝ (v · t) (mirror k x) = fderiv ℝ (v · t) x := by
    rcases hx with hx | hx
    · rw [(mirror_fixes k x).2 hx]
    · have hshift : mirror k x + EuclideanSpace.single k 1 = x := by
        ext j
        by_cases hj : j = k
        · subst hj
          simp [hx]
          norm_num
        · simp [hj]
      have hper : (fun y => v (y + EuclideanSpace.single k 1) t) = (v · t) :=
        funext fun y => hsol.isOnePeriodic_velocity t ht y k
      have h2 := fderiv_comp_add_right (𝕜 := ℝ) (f := (v · t)) (x := mirror k x) (EuclideanSpace.single k 1)
      rw [hper, hshift] at h2
      exact h2
  have h1 := congrArg (fun A : Space n →L[ℝ] Space n => A (EuclideanSpace.single k 1) i)
    (fderiv_comp_mirror_vec k hd x)
  simp only [← e] at h1
  simp only [ContinuousLinearMap.comp_apply, mirrorCLM_apply, hm, mirror_single_self, map_neg,
    PiLp.neg_apply, mirror_apply_of_ne k hi] at h1
  linarith

/-! ### The whole fluid pushed to and fro -/

private lemma laplacian_const (c x : Space n) : Δ (fun _ : Space n => c) x = 0 := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin n) ℝ)]
  simp [iteratedFDeriv_two_apply]

/-- The whole fluid moves with the velocity `g(t) c`, pushed by the force `g'(t) c`. -/
theorem pushed (nu : ℝ) (c : Space n) {g g' : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hd : ∀ t, HasDerivAt g (g' t) t) :
    NavierStokesExistenceAndSmoothnessPeriodic nu (fun _ => g 0 • c) (fun _ t => g' t • c) (fun _ t => g t • c)
      fun _ _ => 0 := by
  refine ⟨⟨fun x t ht => ?_, fun x t _ => ?_, fun _ => rfl, ?_, contDiffOn_const⟩, fun _ _ _ _ => rfl,
    fun _ _ _ _ => rfl⟩
  · have h1 : derivWithin (fun s => g s • c) (Ici 0) t = g' t • c :=
      ((hd t).smul_const c).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht)
    simp [h1, laplacian_const, gradient]
  · simp [divergence]
  · exact ContDiff.contDiffOn ((hg.comp contDiff_snd).smul contDiff_const)

/-- The same without force, with the pressure `-g'(t) (c · x)`, which does not repeat. The velocity does. -/
theorem pressed (nu : ℝ) (c : Space n) {g g' : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hg' : ContDiff ℝ ∞ g')
    (hd : ∀ t, HasDerivAt g (g' t) t) :
    NavierStokesExistenceAndSmoothness nu (fun _ => g 0 • c) 0 (fun _ t => g t • c)
      (fun x t => -(g' t * inner ℝ c x)) ∧ ∀ t, IsOnePeriodic fun _ : Space n => g t • c := by
  refine ⟨⟨fun x t ht => ?_, fun x t _ => ?_, fun _ => rfl, ?_, ?_⟩, fun _ _ _ => rfl⟩
  · have h1 : derivWithin (fun s => g s • c) (Ici 0) t = g' t • c :=
      ((hd t).smul_const c).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht)
    have h2 : gradient (fun x : Space n => -(g' t * inner ℝ c x)) x = -(g' t • c) := by
      have h3 : HasFDerivAt (fun x : Space n => -(g' t * inner ℝ c x)) (-(g' t • innerSL ℝ c)) x :=
        ((innerSL ℝ c).hasFDerivAt.const_mul (g' t)).fun_neg
      refine ext_inner_right ℝ fun y => ?_
      rw [gradient, h3.fderiv, InnerProductSpace.toDual_symm_apply]
      simp [inner_neg_left, inner_smul_left]
    simp [h1, h2, laplacian_const]
  · simp [divergence]
  · exact ContDiff.contDiffOn ((hg.comp contDiff_snd).smul contDiff_const)
  · exact ContDiff.contDiffOn ((hg'.comp contDiff_snd).mul (contDiff_const.inner ℝ contDiff_fst)).neg

/-- **The mirror theorem fails with a force.** The fluid at rest is symmetric. A constant force across the wall, which
is smooth and repeats, drives it through the wall. -/
theorem needs_no_force (nu : ℝ) (k : Fin n) : ∃ v p,
    NavierStokesExistenceAndSmoothnessPeriodic nu 0 (fun _ _ => EuclideanSpace.single k 1) v p ∧
    ∀ t > 0, ∀ x, 0 < v x t k := by
  have h := pushed nu (EuclideanSpace.single k 1 : Space n) contDiff_id fun t => hasDerivAt_id t
  simp only [id, zero_smul, one_smul] at h
  exact ⟨fun _ t => t • EuclideanSpace.single k 1, fun _ _ => 0, h, fun t ht x => by simpa using ht⟩

/-- **The pressure must repeat too.** Without force, from rest, with a velocity that repeats: a pressure that falls
steadily across the wall drives the fluid through it. -/
theorem needs_periodic_pressure (nu : ℝ) (k : Fin n) : ∃ v p,
    NavierStokesExistenceAndSmoothness nu (0 : Space n → Space n) 0 v p ∧ (∀ t, IsOnePeriodic (v · t)) ∧
    ∀ t > 0, ∀ x, 0 < v x t k := by
  have h := pressed nu (EuclideanSpace.single k 1 : Space n) contDiff_id contDiff_const fun t => hasDerivAt_id t
  simp only [id, zero_smul] at h
  exact ⟨fun _ t => t • EuclideanSpace.single k 1, _, h.1, h.2, fun t ht x => by simpa using ht⟩

/-! ### Rhythm -/

open LeanBoard.HeightIndep.Test in
/-- **Friction is needed for "no rhythm".** Without it the drifting corkscrew comes back at the time 1, and it is not a
constant wind. -/
theorem rhythm_without_friction : PeriodicSolutionOn (Icc 0 1) 0 (drift 0 · 0) (drift 0) (fun _ _ => 0) ∧
    (∀ x, drift 0 x 1 = drift 0 x 0) ∧ ¬ ∃ c, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, drift 0 x t = c := by
  refine ⟨drift_solution 0 (uniqueDiffOn_Icc one_pos), fun x => ?_, ?_⟩
  · have h : 2 * Real.pi * (x 1 - 1) = 2 * Real.pi * x 1 - 2 * Real.pi := by ring
    simp [drift, fade, h]
  · rintro ⟨c, hc⟩
    obtain ⟨t, ht, x, hx⟩ := (drift_changes 0 one_pos).1
    exact hx ((hc t ht x).trans (hc 0 ⟨le_rfl, zero_le_one⟩ x).symm)

private lemma swing_not_const {c : Space n} (hc : c ≠ 0) :
    ¬ ∃ d, ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ _ : Space n, Real.sin t • c = d := by
  rintro ⟨d, hd⟩
  have hp := Real.pi_pos
  have h1 := hd (Real.pi / 2) ⟨by linarith, by linarith⟩ 0
  have h0 := hd 0 ⟨le_rfl, by linarith⟩ 0
  rw [Real.sin_pi_div_two, one_smul] at h1
  rw [Real.sin_zero, zero_smul] at h0
  exact hc (h1.trans h0.symm)

/-- **"No rhythm" fails with a force.** A force that swings makes the fluid swing, with friction too. -/
theorem rhythm_with_force (nu : ℝ) {c : Space n} (hc : c ≠ 0) :
    NavierStokesExistenceAndSmoothnessPeriodic nu (fun _ => Real.sin 0 • c) (fun _ t => Real.cos t • c)
      (fun _ t => Real.sin t • c) (fun _ _ => 0) ∧ Real.sin (2 * Real.pi) • c = Real.sin 0 • c ∧
    ¬ ∃ d, ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ _ : Space n, Real.sin t • c = d :=
  ⟨pushed nu c Real.contDiff_sin Real.hasDerivAt_sin, by simp, swing_not_const hc⟩

/-- **The pressure must repeat** here too: a pressure that swings, without force, makes the fluid swing. -/
theorem rhythm_without_periodic_pressure (nu : ℝ) {c : Space n} (hc : c ≠ 0) :
    NavierStokesExistenceAndSmoothness nu (fun _ => Real.sin 0 • c) 0 (fun _ t => Real.sin t • c)
      (fun x t => -(Real.cos t * inner ℝ c x)) ∧ Real.sin (2 * Real.pi) • c = Real.sin 0 • c ∧
    ¬ ∃ d, ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ _ : Space n, Real.sin t • c = d :=
  ⟨(pressed nu c Real.contDiff_sin Real.contDiff_cos Real.hasDerivAt_sin).1, by simp, swing_not_const hc⟩

end LeanBoard.Mirror.Attack
