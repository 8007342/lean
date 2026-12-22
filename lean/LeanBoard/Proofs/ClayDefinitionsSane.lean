import LeanBoard.Defs.ClayNavierStokes

/-!
# The definitions of Clay's four statements behave sensibly

The last test: with velocity `t c` and no force, the gradient of the pressure must be `-c`. So the pressure
changes by `-cᵢ` over one period in direction `i`, and a periodic pressure forces `c = 0`.
-/

open ContDiff Set InnerProductSpace MeasureTheory
open scoped Laplacian

namespace ClayNavierStokes

/-- Five tests of the definitions behind `ClayA` to `ClayD`. They say nothing about whether any of the four
is true. -/
theorem clay_definitions_sane :
    -- rest is a solution on all of space, from allowed data
    (∀ (n : ℕ) (nu : ℝ), InitialVelocityConditionDecay (0 : Space n → Space n) ∧
      ForceConditionDecay (0 : Space n → ℝ → Space n) ∧
      NavierStokesExistenceAndSmoothnessRn (n := n) nu 0 0 0 0) ∧
    -- a constant flow is a periodic solution
    (∀ (n : ℕ) (nu : ℝ) (c : Space n), InitialVelocityConditionPeriodic (fun _ : Space n => c) ∧
      NavierStokesExistenceAndSmoothnessPeriodic nu (fun _ => c) 0 (fun _ _ => c) (fun _ _ => 0)) ∧
    -- the flow `x ↦ x`, which spreads out everywhere, starts no solution, whatever the force
    (∀ (nu : ℝ) (f : Space 3 → ℝ → Space 3),
      ¬ ∃ v p, NavierStokesExistenceAndSmoothness nu (fun x => x) f v p) ∧
    -- with a pressure that is not periodic, a fluid at rest can speed up without any force
    (∀ (n : ℕ) (nu : ℝ) (c : Space n), NavierStokesExistenceAndSmoothness nu 0 0
      (fun _ t => t • c) (fun x _ => -inner ℝ c x)) ∧
    -- a periodic pressure rules that out
    (∀ (n : ℕ) (nu : ℝ) (c : Space n), c ≠ 0 →
      ¬ ∃ p, NavierStokesExistenceAndSmoothnessPeriodic nu 0 0 (fun _ t => t • c) p) := by
  have hder : ∀ {n : ℕ} (c : Space n) (t : ℝ), 0 ≤ t →
      derivWithin (fun s : ℝ => s • c) (Ici 0) t = c := by
    intro n c t ht
    have h := ((hasDerivAt_id t).smul_const c).hasDerivWithinAt (s := Ici 0)
    simpa using h.derivWithin (uniqueDiffOn_Ici 0 t ht)
  refine ⟨fun n nu => ⟨⟨⟨fun x => by simp [divergence], contDiff_const⟩, fun m K => ⟨0, fun x => ?_⟩⟩,
      ⟨⟨contDiffOn_const (c := (0 : Space n))⟩, fun m K => ⟨0, fun x t _ => ?_⟩⟩,
      ⟨⟨fun x t _ => ?_, fun x t _ => ?_, fun x => rfl, contDiffOn_const (c := (0 : Space n)),
        contDiffOn_const (c := (0 : ℝ))⟩, fun t _ => ?_, ⟨1, fun t _ => ?_⟩⟩⟩,
    fun n nu c => ⟨⟨⟨fun x => by simp [divergence], contDiff_const⟩, fun x i => rfl⟩,
      ⟨⟨fun x t _ => ?_, fun x t _ => ?_, fun x => rfl, contDiffOn_const, contDiffOn_const⟩,
        fun t _ x i => rfl, fun t _ x i => rfl⟩⟩,
    fun nu f => ?_, fun n nu c => ⟨fun x t ht => ?_, fun x t _ => ?_, fun x => ?_, ?_, ?_⟩,
    fun n nu c hc => ?_⟩
  · simp
  · have : (↿(0 : Space n → ℝ → Space n)) = 0 := rfl
    rw [this]; simp
  · simp [gradient]
  · simp [divergence]
  · simp
  · simp
  · simp [gradient]
  · simp [divergence]
  · rintro ⟨v, p, h⟩
    have h1 := h.div_free 0 0 le_rfl
    have h2 : (fun x => v x 0) = fun x => x := funext h.initial_condition
    rw [h2] at h1
    simp [divergence] at h1
  · have hg : gradient (fun x : Space n => -inner ℝ c x) x = -c := by
      have h : HasFDerivAt (fun x : Space n => -inner ℝ c x) (-(innerSL ℝ c)) x :=
        ((innerSL ℝ c).hasFDerivAt).neg
      rw [gradient, h.fderiv, map_neg]
      congr 1
      exact (InnerProductSpace.toDual ℝ (Space n)).symm_apply_apply c
    simp only [hder c t ht, hg]
    simp
  · simp [divergence]
  · simp
  · exact (contDiff_snd.smul contDiff_const).contDiffOn
  · exact ((contDiff_const.inner ℝ contDiff_fst).neg).contDiffOn
  · rintro ⟨p, h⟩
    have hps : ContDiff ℝ ∞ (fun x => p x 0) := by
      have : ContDiff ℝ ∞ (fun x : Space n => ((x, 0) : Space n × ℝ)) := by fun_prop
      exact contDiffOn_univ.mp (h.pressure_smooth.comp this.contDiffOn
        (fun x _ => ⟨mem_univ _, by simp⟩))
    have hgr : ∀ x, gradient (fun x => p x 0) x = -c := by
      intro x
      have := h.navier_stokes x 0 le_rfl
      simp only [hder c 0 le_rfl] at this
      simp at this
      rw [this, neg_neg]
    have hfd : ∀ x, fderiv ℝ (fun x => p x 0) x = -(innerSL ℝ c) := by
      intro x
      have := congrArg (InnerProductSpace.toDual ℝ (Space n)) (hgr x)
      rw [gradient, LinearIsometryEquiv.apply_symm_apply, map_neg] at this
      exact this
    have hconst := is_const_of_fderiv_eq_zero (𝕜 := ℝ) (f := fun x => p x 0 + innerSL ℝ c x)
      ((hps.differentiable (by simp)).add (innerSL ℝ c).differentiable) (fun x => by
        have := (((hps.differentiable (by simp)) x).hasFDerivAt.add (innerSL ℝ c).hasFDerivAt).fderiv
        rw [hfd x, neg_add_cancel] at this
        exact this)
    apply hc
    ext i
    have h1 := hconst (0 + EuclideanSpace.single i 1) 0
    have h2 := h.isOnePeriodic_pressure 0 le_rfl 0 i
    simp only at h1 h2
    rw [h2, map_add, map_zero, zero_add] at h1
    have h3 : (innerSL ℝ c) (EuclideanSpace.single i 1) = 0 := by linarith
    simpa [EuclideanSpace.inner_single_right] using h3

end ClayNavierStokes
