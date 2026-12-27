import LeanBoard.Defs.PeriodicSolutionOn
import LeanBoard.NS3D.ClayTimes
import LeanBoard.NS3D.LocalGlobal

/-!
# A smooth periodic flow in space stays smooth for a short time

The proof is in `LeanBoard/NS3D/`; `LocalGlobal.lean` joins its three parts: the start as a sum of waves (`FourierBridge.lean`),
the limit of solutions with finitely many waves (`Compactness.lean`), and the velocity and pressure made from that limit
(`Reconstruct.lean`).
-/

open Set LeanBoard

namespace ClayNavierStokes

/-- **Smooth for a short time.** Every smooth periodic flow in space without divergence is the start of a smooth
periodic solution on some interval `[0, T]` with `T > 0`. It does not say how long `T` is, or that the solution
goes on for all times. -/
theorem ns3d_short_time {nu : ℝ} (hnu : 0 < nu) {u₀ : Space 3 → Space 3} (hu₀ : InitialVelocityConditionPeriodic u₀) :
    ∃ T > 0, ∃ v p, PeriodicSolutionOn (Icc 0 T) nu u₀ v p := by
  obtain ⟨T, v, p, hT, h⟩ := NS3D.ns3d_local_regularity hnu hu₀
  exact ⟨T, hT, v, p, NS3D.periodicSolutionOn_Icc.2 h⟩

end ClayNavierStokes
