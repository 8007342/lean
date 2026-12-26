import Mathlib
import LeanBoard.NS3D.LocalH1
import LeanBoard.NS3D.InitialH1
import LeanBoard.NS3D.TimeSet
import LeanBoard.NS3D.Compactness
import LeanBoard.NS3D.Reconstruct

/-!
# X6 and E4: bounded enstrophy gives a smooth continuation past `T`

A smooth start with `|u₀|²_{L²} + |∇u₀|²_{L²} ≤ R` has a smooth solution up to a time that depends only on `ν` and `R`
(`ns3d_local_regularity_uniform`). For a solution on `[0, T)` with bounded enstrophy one `R` serves for all times,
because the energy does not grow. Restart close enough to `T`, and glue. This says nothing about whether the
enstrophy stays bounded: that is the open question.
Statements: `LeanBoard/Drafts/NSExtend.lean` and `LeanBoard/Drafts/NSNext.lean`;
plan: `plan/ns-next.md`, Phase 2.
-/

open MeasureTheory Set Filter Topology Complex
open scoped BigOperators ContDiff Laplacian

namespace LeanBoard.NS3D

/-- **X6:** M12 in the uniform form that a restart needs: one time for all smooth starts whose energy and squared
gradient add up to at most `R`. -/
theorem ns3d_local_regularity_uniform {nu : ℝ} (hnu : 0 < nu) (R : ℝ) :
    ∃ T : ℝ, 0 < T ∧ ∀ u₀ : ClayNavierStokes.Space 3 → ClayNavierStokes.Space 3,
      ClayNavierStokes.InitialVelocityConditionPeriodic u₀ →
      ((∫ x in {x : ClayNavierStokes.Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, ‖u₀ x‖ ^ 2) +
        ∫ x in {x : ClayNavierStokes.Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, ‖fderiv ℝ u₀ x‖ ^ 2) ≤ R →
      ∃ v p, LocalNavierStokesPeriodic nu T u₀ v p := by
  obtain ⟨T, M, hT, -, hH1⟩ := galerkin3_local_H1_bound_uniform hnu (3 * R)
  refine ⟨T, hT, fun u₀ hu₀ hR => ?_⟩
  obtain ⟨m₀, hdec, hreal, hdiv, heval, hm⟩ := initial_data_to_modes3_H1 hu₀
  have h1 : MemH3 1 m₀ := by simpa using hdec 1
  have h2 : MemH3 2 m₀ := by simpa using hdec 2
  have hH2 := galerkin3_H2_bound_of_H1 hnu hT.le h2 ⟨M, hH1 m₀ h1 (hm.trans (by linarith))⟩
  obtain ⟨vHat, hv_reg, hv_init, hv_smooth, hv_dt, hv_ode⟩ :=
    diagonal_limit_modes3_on hnu hT hdec hreal hdiv hH2
  exact reconstruct_local_solution3 hnu hT heval hv_reg hv_init hv_smooth hv_dt hv_ode

/-- A solution at a fixed time is an allowed start. -/
theorem halfOpen_slice {nu T : ℝ} {u₀ : ClayNavierStokes.Space 3 → ClayNavierStokes.Space 3}
    {v : ClayNavierStokes.Space 3 → ℝ → ClayNavierStokes.Space 3} {p : ClayNavierStokes.Space 3 → ℝ → ℝ}
    (hsol : HalfOpenNavierStokesPeriodic nu T u₀ v p) {t : ℝ} (ht : t ∈ Ico 0 T) :
    ClayNavierStokes.InitialVelocityConditionPeriodic (v · t) := by
  refine ⟨⟨fun x => hsol.div_free x t ht, ?_⟩, hsol.isOnePeriodic_velocity t ht⟩
  exact contDiffOn_univ.1 (hsol.velocity_smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn
    fun _ _ => ⟨mem_univ _, ht⟩)

/-- **E4 (Phase 2 Target):** Bounded enstrophy on `[0, T)` implies smooth continuation past `T`
for 3D periodic Navier–Stokes. -/
theorem ns3d_bounded_enstrophy_extends {nu T : ℝ} (hnu : 0 < nu) (hT : 0 < T)
    {u₀ : ClayNavierStokes.Space 3 → ClayNavierStokes.Space 3}
    (hu₀ : ClayNavierStokes.InitialVelocityConditionPeriodic u₀)
    {v : ClayNavierStokes.Space 3 → ℝ → ClayNavierStokes.Space 3}
    {p : ClayNavierStokes.Space 3 → ℝ → ℝ}
    (hsol : HalfOpenNavierStokesPeriodic nu T u₀ v p)
    (henst : ∃ E : ℝ, ∀ t ∈ Ico (0 : ℝ) T,
      (∫ x in {x : ClayNavierStokes.Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1},
        ‖fderiv ℝ (v · t) x‖ ^ 2) ≤ E) :
    ∃ δ v' p', 0 < δ ∧ LocalNavierStokesPeriodic nu (T + δ) u₀ v' p' ∧
      (∀ x, ∀ t ∈ Ico (0 : ℝ) T, v' x t = v x t) := by
  have _ := hu₀
  obtain ⟨E, hE⟩ := henst
  obtain ⟨τ, hτ, hloc⟩ := ns3d_local_regularity_uniform hnu
    ((∫ x in {x : ClayNavierStokes.Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, ‖u₀ x‖ ^ 2) + E)
  have ht₀ : max 0 (T - τ / 2) ∈ Ico 0 T := ⟨le_max_left _ _, max_lt hT (by linarith)⟩
  have hlt : T < max 0 (T - τ / 2) + τ := by linarith [le_max_right 0 (T - τ / 2)]
  obtain ⟨w, q, hw⟩ := hloc _ (halfOpen_slice hsol ht₀)
    (add_le_add (halfOpen_energy_le hnu.le hsol ht₀) (hE _ ht₀))
  obtain ⟨v', p', h1, h2⟩ := glue_restart hnu.le ht₀ hlt hsol hw
  refine ⟨max 0 (T - τ / 2) + τ - T, v', p', by linarith, ?_, h2⟩
  rwa [add_sub_cancel]

/-- **The corollary in plain form.** If a smooth periodic solution on `[0, T)` cannot be continued past `T`, then its
enstrophy exceeds every bound on `[0, T)`. Nobody knows whether such a solution exists. -/
theorem ns3d_enstrophy_unbounded_of_not_extends {nu T : ℝ} (hnu : 0 < nu) (hT : 0 < T)
    {u₀ : ClayNavierStokes.Space 3 → ClayNavierStokes.Space 3}
    {v : ClayNavierStokes.Space 3 → ℝ → ClayNavierStokes.Space 3}
    {p : ClayNavierStokes.Space 3 → ℝ → ℝ}
    (hsol : HalfOpenNavierStokesPeriodic nu T u₀ v p)
    (hstop : ¬ ∃ δ v' p', 0 < δ ∧ LocalNavierStokesPeriodic nu (T + δ) u₀ v' p' ∧
      (∀ x, ∀ t ∈ Ico (0 : ℝ) T, v' x t = v x t)) :
    ∀ E : ℝ, ∃ t ∈ Ico (0 : ℝ) T,
      E < ∫ x in {x : ClayNavierStokes.Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, ‖fderiv ℝ (v · t) x‖ ^ 2 := by
  by_contra h
  push Not at h
  have h0 : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, hT⟩
  have hu₀ : ClayNavierStokes.InitialVelocityConditionPeriodic u₀ := by
    have e : (v · 0) = u₀ := funext hsol.initial_condition
    exact e ▸ halfOpen_slice hsol h0
  exact hstop (ns3d_bounded_enstrophy_extends hnu hT hu₀ hsol h)

end LeanBoard.NS3D
