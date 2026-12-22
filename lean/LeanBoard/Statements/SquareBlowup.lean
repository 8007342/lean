import Mathlib

/-!
# Statement: `u' = u²` blows up exactly at time `1/u(0)`

Trusted: this file's hash is in `lean/statements.lock`. Proofs go in `LeanBoard/Proofs/`.
A classical fact, stated for this project (rung 3 of the ladder in
`research/lean/millennium-formalisation-status.md`).
-/

open Set Filter Topology

namespace NavierStokes

/-- Let `a > 0`. Every solution of `u' = u²`, `u 0 = a` on `[0, T)` has `T ≤ 1/a` and equals `a / (1 - a t)`.
That formula is a solution on `[0, 1/a)`, and it tends to infinity as `t` approaches `1/a`. -/
theorem square_blowup (a : ℝ) (ha : 0 < a) :
    (∀ (T : ℝ) (u : ℝ → ℝ), u 0 = a →
      (∀ t ∈ Ico 0 T, HasDerivWithinAt u (u t ^ 2) (Ico 0 T) t) →
        T ≤ 1 / a ∧ ∀ t ∈ Ico 0 T, u t = a / (1 - a * t)) ∧
    (∀ t ∈ Ico 0 (1 / a), HasDerivAt (fun s => a / (1 - a * s)) ((a / (1 - a * t)) ^ 2) t) ∧
    Tendsto (fun t => a / (1 - a * t)) (𝓝[<] (1 / a)) atTop := by
  sorry

end NavierStokes
