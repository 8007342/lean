import LeanBoard.NS2D.Global

/-!
# Smooth periodic flows in the plane exist for all time

The proof is in `LeanBoard/NS2D/`; `Global.lean` joins its three parts: the start as a sum of waves (`FourierBridge.lean`),
the limit of solutions with finitely many waves (`Compactness.lean`), and the velocity and pressure made from that limit
(`Reconstruct.lean`).
-/

namespace ClayNavierStokes

/-- Take a smooth flow in the plane without divergence that repeats with period 1 in both directions. For every
viscosity `nu > 0` and without outside force, it is the start of a solution of the Navier–Stokes equations for all times
`t ≥ 0`: a velocity `v` and a pressure `p`, both smooth and periodic. -/
theorem plane_global_regularity {nu : ℝ} (hnu : 0 < nu)
    {u₀ : Space 2 → Space 2} (hu₀ : InitialVelocityConditionPeriodic u₀) :
    ∃ v p, NavierStokesExistenceAndSmoothnessPeriodic nu u₀ 0 v p :=
  LeanBoard.NS2D.ns2d_global_regularity hnu hu₀

end ClayNavierStokes
