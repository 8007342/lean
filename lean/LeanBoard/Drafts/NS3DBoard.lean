import LeanBoard.Defs.ClayNavierStokes
import LeanBoard.NS3D.Continuation
import LeanBoard.NS3D.LocalGlobal

/-!
# DRAFT for the board: smooth periodic flow in space, for a short time and past `T`

**Status: DRAFT, not trusted.** The proposed statements are `ns3d_short_time` and `ns3d_continuation`, with the
corollary `ns3d_breakdown`. They need one new definition, `PeriodicSolutionOn`. It is Clay's periodic solution
(`NavierStokesExistenceAndSmoothnessPeriodic`) without force and with a set of times `J` in the place of `[0, ∞)`;
`periodicSolutionOn_Ici` proves that `J = [0, ∞)` gives back Clay's own definition. The proofs here only translate from
`LeanBoard/NS3D/`.

Points to attack:
* `derivWithin` is a true derivative only at points where `J` has no gap. `[0, T]` and `[0, T)` with `0 < T` are fine; a
  single point is not, so `0 < T` must stay in the statements.
* `initial_condition` speaks of the time 0, so `J` should contain 0. Both statements use such `J`.
* `‖fderiv ℝ (v · t) x‖` is the operator norm of the gradient. Its square lies between a third of the sum of the
  squares of the nine partial derivatives and that sum. For smooth periodic flows without divergence the integral
  of the sum is that of the squared vorticity, the usual enstrophy. So "bounded" means the same for both.
* Only the velocity is continued. The pressure is fixed up to a function of time, and `p'` may differ from `p` by one.
* Whether a flow as in `ns3d_breakdown` exists is not settled.
-/

open ContDiff Set InnerProductSpace MeasureTheory
open scoped Laplacian

namespace LeanBoard.Drafts.NS3DBoard

open ClayNavierStokes

variable {n : ℕ}

/-- `(v, p)` is a smooth 1-periodic solution of the Navier–Stokes equations without force, with viscosity `ν` and the
starting flow `u₀`, for the times in `J`. This is Clay's definition with `J` in the place of `[0, ∞)`. -/
structure PeriodicSolutionOn (J : Set ℝ) (nu : ℝ) (u₀ : Space n → Space n)
    (v : Space n → ℝ → Space n) (p : Space n → ℝ → ℝ) : Prop where
  /-- The equation `∂v/∂t + (v · ∇)v = νΔv - ∇p`. -/
  navier_stokes : ∀ x, ∀ t ∈ J,
    derivWithin (v x ·) J t + fderiv ℝ (v · t) x (v x t) = nu • Δ (v · t) x - gradient (p · t) x
  /-- The flow neither spreads out nor piles up anywhere. -/
  div_free : ∀ x, ∀ t ∈ J, divergence (v · t) x = 0
  /-- At time 0 the flow is `u₀`. -/
  initial_condition : ∀ x, v x 0 = u₀ x
  /-- The velocity is smooth in space and time together, up to the ends of `J` that belong to `J`. -/
  velocity_smooth : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ J)
  /-- So is the pressure. -/
  pressure_smooth : ContDiffOn ℝ ∞ (↿p) (univ ×ˢ J)
  /-- The velocity repeats with period 1 in every direction. -/
  isOnePeriodic_velocity : ∀ t ∈ J, IsOnePeriodic (v · t)
  /-- So does the pressure. -/
  isOnePeriodic_pressure : ∀ t ∈ J, IsOnePeriodic (p · t)

/-! ## Checks of the definition -/

/-- For all times from 0 on, this is Clay's periodic solution without force. -/
theorem periodicSolutionOn_Ici {nu : ℝ} {u₀ : Space n → Space n} {v : Space n → ℝ → Space n} {p : Space n → ℝ → ℝ} :
    PeriodicSolutionOn (Ici 0) nu u₀ v p ↔ NavierStokesExistenceAndSmoothnessPeriodic nu u₀ 0 v p := by
  constructor
  · intro h
    exact ⟨⟨fun x t ht => by simpa using h.navier_stokes x t ht, h.div_free, h.initial_condition, h.velocity_smooth,
      h.pressure_smooth⟩, h.isOnePeriodic_velocity, h.isOnePeriodic_pressure⟩
  · intro h
    exact ⟨fun x t ht => by simpa using h.navier_stokes x t ht, h.div_free, h.initial_condition, h.velocity_smooth,
      h.pressure_smooth, h.isOnePeriodic_velocity, h.isOnePeriodic_pressure⟩

theorem periodicSolutionOn_Icc {nu T : ℝ} {u₀ : Space 3 → Space 3} {v : Space 3 → ℝ → Space 3} {p : Space 3 → ℝ → ℝ} :
    PeriodicSolutionOn (Icc 0 T) nu u₀ v p ↔ NS3D.LocalNavierStokesPeriodic nu T u₀ v p :=
  ⟨fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, e, f, g⟩, fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, e, f, g⟩⟩

theorem periodicSolutionOn_Ico {nu T : ℝ} {u₀ : Space 3 → Space 3} {v : Space 3 → ℝ → Space 3} {p : Space 3 → ℝ → ℝ} :
    PeriodicSolutionOn (Ico 0 T) nu u₀ v p ↔ NS3D.HalfOpenNavierStokesPeriodic nu T u₀ v p :=
  ⟨fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, e, f, g⟩, fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, e, f, g⟩⟩

/-! ## The proposed statements -/

/-- **Smooth for a short time.** Every smooth periodic flow in space without divergence is the start of a smooth
periodic solution on some interval `[0, T]` with `T > 0`. It does not say how long `T` is, or that the solution
goes on for all times. -/
theorem ns3d_short_time {nu : ℝ} (hnu : 0 < nu) {u₀ : Space 3 → Space 3} (hu₀ : InitialVelocityConditionPeriodic u₀) :
    ∃ T > 0, ∃ v p, PeriodicSolutionOn (Icc 0 T) nu u₀ v p := by
  obtain ⟨T, v, p, hT, h⟩ := NS3D.ns3d_local_regularity hnu hu₀
  exact ⟨T, hT, v, p, periodicSolutionOn_Icc.2 h⟩

/-- **Smooth as long as the gradient stays bounded in the mean.** Let a smooth periodic solution in space be given for
the times `0 ≤ t < T`, and let the integral of the squared gradient of its velocity over one period stay below some `E`.
Then there is a smooth periodic solution up to some later time `T' > T` with the same velocity before `T`. It does
not say that such an `E` always exists. -/
theorem ns3d_continuation {nu T : ℝ} (hnu : 0 < nu) (hT : 0 < T) {u₀ : Space 3 → Space 3}
    {v : Space 3 → ℝ → Space 3} {p : Space 3 → ℝ → ℝ} (hsol : PeriodicSolutionOn (Ico 0 T) nu u₀ v p)
    (hbound : ∃ E : ℝ, ∀ t ∈ Ico 0 T,
      (∫ x in {x : Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, ‖fderiv ℝ (v · t) x‖ ^ 2) ≤ E) :
    ∃ T' > T, ∃ v' p', PeriodicSolutionOn (Icc 0 T') nu u₀ v' p' ∧ ∀ x, ∀ t ∈ Ico 0 T, v' x t = v x t := by
  have h := periodicSolutionOn_Ico.1 hsol
  have hu₀ : InitialVelocityConditionPeriodic u₀ := by
    have e : (v · 0) = u₀ := funext h.initial_condition
    exact e ▸ NS3D.halfOpen_slice h ⟨le_rfl, hT⟩
  obtain ⟨δ, v', p', hδ, h1, h2⟩ := NS3D.ns3d_bounded_enstrophy_extends hnu hT hu₀ h hbound
  exact ⟨T + δ, by linarith, v', p', periodicSolutionOn_Icc.2 h1, h2⟩

/-- **The same, turned around.** If a smooth periodic solution for the times `0 ≤ t < T` has no continuation past `T`,
then the integral of its squared gradient exceeds every bound before `T`. Whether such a solution
exists is not settled. -/
theorem ns3d_breakdown {nu T : ℝ} (hnu : 0 < nu) (hT : 0 < T) {u₀ : Space 3 → Space 3}
    {v : Space 3 → ℝ → Space 3} {p : Space 3 → ℝ → ℝ} (hsol : PeriodicSolutionOn (Ico 0 T) nu u₀ v p)
    (hstop : ¬ ∃ T' > T, ∃ v' p', PeriodicSolutionOn (Icc 0 T') nu u₀ v' p' ∧ ∀ x, ∀ t ∈ Ico 0 T, v' x t = v x t) :
    ∀ E : ℝ, ∃ t ∈ Ico 0 T, E < ∫ x in {x : Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, ‖fderiv ℝ (v · t) x‖ ^ 2 := by
  by_contra h
  push Not at h
  exact hstop (ns3d_continuation hnu hT hsol h)

end LeanBoard.Drafts.NS3DBoard
