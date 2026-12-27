import LeanBoard.Defs.Curl
import LeanBoard.Defs.PeriodicSolutionOn

/-!
# DRAFT: the helicity of a flow without friction does not change

**Status: DRAFT, not trusted.** The proposed statement is `helicity_conserved`. The proofs are in `LeanBoard/Helicity/`.
Known mathematics (Moreau 1961, Moffatt 1969). The helicity is the integral of `v · curl v` over one period. It measures
how the vortex lines are linked.
-/

open Set MeasureTheory ClayNavierStokes

namespace LeanBoard.Helicity

/-- The integral below is a true one: at every time the function has an integral over the unit cell. So the theorem does
not live on Lean's rule that a missing integral is 0. -/
theorem helicity_integrable {J : Set ℝ} {nu : ℝ} {u₀ : Space 3 → Space 3} {v : Space 3 → ℝ → Space 3}
    {p : Space 3 → ℝ → ℝ} (h : PeriodicSolutionOn J nu u₀ v p) : ∀ t ∈ J,
    IntegrableOn (fun x => inner ℝ (v x t) (curl (v · t) x)) {x : Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1} := by
  sorry

/-- **Helicity is conserved.** For a smooth periodic flow in space without friction (viscosity 0) and without outside
force, for the times from 0 to `T`, the integral of `v · curl v` over the unit cell is the same at every time as at the
start. -/
theorem helicity_conserved {T : ℝ} (hT : 0 < T) {u₀ : Space 3 → Space 3} {v : Space 3 → ℝ → Space 3}
    {p : Space 3 → ℝ → ℝ} (h : PeriodicSolutionOn (Icc 0 T) 0 u₀ v p) : ∀ t ∈ Icc 0 T,
    ∫ x in {x : Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, inner ℝ (v x t) (curl (v · t) x) =
      ∫ x in {x : Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, inner ℝ (v x 0) (curl (v · 0) x) := by
  sorry

/-- The law with friction, at every time from 0 to `T`, one-sided at the two ends: the helicity changes at the rate
`-2ν ∫ curl v · curl curl v`. -/
theorem helicity_law {nu T : ℝ} (hT : 0 < T) {u₀ : Space 3 → Space 3} {v : Space 3 → ℝ → Space 3}
    {p : Space 3 → ℝ → ℝ} (h : PeriodicSolutionOn (Icc 0 T) nu u₀ v p) : ∀ t ∈ Icc 0 T,
    HasDerivWithinAt (fun s => ∫ x in {x : Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, inner ℝ (v x s) (curl (v · s) x))
      (-2 * nu * ∫ x in {x : Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1},
        inner ℝ (curl (v · t) x) (curl (curl (v · t)) x)) (Icc 0 T) t := by
  sorry

end LeanBoard.Helicity
