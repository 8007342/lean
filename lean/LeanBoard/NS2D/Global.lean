import LeanBoard.NS2D.FourierBridge
import LeanBoard.NS2D.Compactness
import LeanBoard.NS2D.Reconstruct

/-! L15: smooth periodic flows in two dimensions stay smooth for all time (Ladyzhenskaya). Plan: `plan/ns-2d.md`.
Proved only when `Compactness.lean` (L12) is: check with `#print axioms`. -/

namespace LeanBoard.NS2D

theorem ns2d_global_regularity {nu : ℝ} (hnu : 0 < nu)
    {u₀ : ClayNavierStokes.Space 2 → ClayNavierStokes.Space 2}
    (hu₀ : ClayNavierStokes.InitialVelocityConditionPeriodic u₀) :
    ∃ v p, ClayNavierStokes.NavierStokesExistenceAndSmoothnessPeriodic nu u₀ 0 v p := by
  obtain ⟨m₀, hdec, hreal, hdiv, heval⟩ := initial_data_to_modes hu₀
  obtain ⟨vHat, hv_reg, hv_init, hv_smooth, hv_dt, hv_ode⟩ := diagonal_limit_modes hnu hdec hreal hdiv
  exact reconstruct_periodic_solution hnu heval hv_reg hv_init hv_smooth hv_dt hv_ode

end LeanBoard.NS2D
