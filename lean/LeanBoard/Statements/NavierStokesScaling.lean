import LeanBoard.Defs.NavierStokes

/-!
# Statement: the scaling law of the Navier–Stokes equations

Trusted: this file's hash is in `lean/statements.lock`. Proofs go in `LeanBoard/Proofs/`.
A classical fact, stated for this project (rung 2 of the ladder in
`research/lean/millennium-formalisation-status.md`).
-/

open MeasureTheory

namespace NavierStokes

/-- If `(u, p)` solves the unforced equations, so does `l u(l²t, lx)`, `l² p(l²t, lx)`, for every `l > 0`.
Its energy is `l^(2-n)` times the energy of `u` at time `l²t`: unchanged in the plane, and smaller
under zoom (`l > 1`) in space. (If the energy is infinite, Lean writes 0 for both sides.) -/
theorem scaling {n : ℕ} {ν l : ℝ} (hl : 0 < l) {u : ℝ → Space n → Space n}
    {p : ℝ → Space n → ℝ} (h : IsSolution ν u p) :
    IsSolution ν (fun t x => l • u (l ^ 2 * t) (l • x)) (fun t x => l ^ 2 * p (l ^ 2 * t) (l • x)) ∧
    ∀ t ≥ 0, ∫ x, ‖l • u (l ^ 2 * t) (l • x)‖ ^ 2 = l ^ (2 - (n : ℤ)) * ∫ x, ‖u (l ^ 2 * t) x‖ ^ 2 := by
  sorry

end NavierStokes
