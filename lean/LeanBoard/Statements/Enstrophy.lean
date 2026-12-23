import LeanBoard.Defs.Vorticity

/-!
# Statement: in the plane, the enstrophy of a smooth periodic flow never grows

Trusted: this file's hash is in `lean/statements.lock`. Proofs go in `LeanBoard/Proofs/`.
A classical fact, stated for this project: a step towards global regularity in the plane
(rung 11 in `research/lean/millennium-formalisation-status.md`).
-/

open MeasureTheory

namespace ClayNavierStokes

/-- For a smooth periodic flow in the plane without outside force, with viscosity `ν ≥ 0`, the integral of the squared
vorticity over one period does not grow with time. It does not say that a solution exists. -/
theorem enstrophy_antitone {nu : ℝ} (hnu : 0 ≤ nu) {u₀ : Space 2 → Space 2}
    {v : Space 2 → ℝ → Space 2} {p : Space 2 → ℝ → ℝ}
    (hv : NavierStokesExistenceAndSmoothnessPeriodic nu u₀ 0 v p) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ∫ x in {x : Space 2 | ∀ i, x i ∈ Set.Ico (0 : ℝ) 1}, vorticity (v · t) x ^ 2 ≤
      ∫ x in {x : Space 2 | ∀ i, x i ∈ Set.Ico (0 : ℝ) 1}, vorticity (v · s) x ^ 2 := by
  sorry

end ClayNavierStokes
