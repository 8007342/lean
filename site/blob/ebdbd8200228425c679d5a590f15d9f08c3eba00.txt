import Mathlib
import LeanBoard.NS3D.FourierBridge
import LeanBoard.NS3D.Compactness
import LeanBoard.NS3D.Reconstruct

/-!
# M12: Local-in-Time Smooth Periodic 3D Navier–Stokes Regularity on `𝕋³`

Assembles the full Phase 1 theorem `ns3d_local_regularity` (`plan/ns-next.md`,
`LeanBoard/Drafts/NSNext.lean`) from M8 (`FourierBridge`), M9 (`Compactness`), and M11 (`Reconstruct`):
every smooth 1-periodic divergence-free 3D initial velocity field `u₀` admits a positive time `T > 0`
and a smooth 1-periodic solution `(v, p)` to the unforced 3D Navier–Stokes equations on `ℝ³ × [0, T]`.
-/

namespace LeanBoard.NS3D

/-- **M12 (Phase 1 Target):** Local-in-time smooth 1-periodic solutions for 3D unforced Navier–Stokes. -/
theorem ns3d_local_regularity {nu : ℝ} (hnu : 0 < nu)
    {u₀ : ClayNavierStokes.Space 3 → ClayNavierStokes.Space 3}
    (hu₀ : ClayNavierStokes.InitialVelocityConditionPeriodic u₀) :
    ∃ T v p, 0 < T ∧ LocalNavierStokesPeriodic nu T u₀ v p := by
  obtain ⟨m₀, hdec, hreal, hdiv, heval⟩ := initial_data_to_modes3 hu₀
  obtain ⟨T, vHat, hT, hv_reg, hv_init, hv_smooth, hv_dt, hv_ode⟩ :=
    diagonal_limit_modes3 hnu hdec hreal hdiv
  obtain ⟨v, p, hsol⟩ :=
    reconstruct_local_solution3 hnu hT heval hv_reg hv_init hv_smooth hv_dt hv_ode
  exact ⟨T, v, p, hT, hsol⟩

end LeanBoard.NS3D
