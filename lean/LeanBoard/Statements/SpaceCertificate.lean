import LeanBoard.Defs.ApproximateFlow

/-!
# Statement: an approximate flow as a certificate

Trusted: this file's hash is in `lean/statements.lock`. Proofs go in `LeanBoard/Proofs/`.
Known mathematics: the idea is of Chernyshenko, Constantin, Robinson and Titi (2007). In Lean, *Toromi* by Adam Hyland
(10 December 2026, https://github.com/Protonk/toromi) has such a certificate and its converse, for viscosity 1 and mean
velocity 0, in another norm. This one is for every viscosity and every mean velocity, with the definitions of the Clay
statements. This is not the prize problem: it speaks about one start at a time, and only if a good approximate flow is
given. Whether every start has a smooth flow for ever is not settled.
-/

open Set MeasureTheory

namespace ClayNavierStokes

/-- **An approximate flow as a certificate.** Take a flow in space with viscosity (friction) `ν > 0`, without outside
force, which repeats with period 1 in every direction and starts as `u₀`. Suppose we have an approximate flow `(w, q)`
for the times from 0 to `T`, found by a computer or by hand, and three numbers:

* `G`, at least the size of the first derivative of `w` at every place and time (how steep `w` is),
* `H`, at least the size of the second derivative of `w` at every place and time (how fast the slope of `w` changes),
* `R`, at least the integral over one box, at every time, of the squared `residual`: what `w` misses in the equation.

**If the inequality `h` holds, and `T` is later than `E / (2 ν³)`, then the exact flow from `u₀` is smooth for ever.**
`E` is the integral of the squared starting speed over one box. In the inequality, `size (u₀ - w(0))` says how far `w`
starts from `u₀`. The factor `e^((4G + 2H + ν)T)` says how much an error can grow. It is very large for a steep flow, so
such a flow needs a very good approximation.

One start needs only one good approximate flow, and a finite calculation can check the inequality. This does not settle
the prize problem: whether every start has a smooth flow for ever is not settled. -/
theorem space_certificate {nu T : ℝ} (hnu : 0 < nu) {u₀ : Space 3 → Space 3}
    (hu₀ : InitialVelocityConditionPeriodic u₀) {w : Space 3 → ℝ → Space 3} {q : Space 3 → ℝ → ℝ}
    (hw : IsApprox T w q) {G H R : ℝ}
    (hG : ∀ t ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (w · t) x‖ ≤ G)
    (hH : ∀ t ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (fderiv ℝ (w · t)) x‖ ≤ H)
    (hR : ∀ t ∈ Icc 0 T, ∫ x in {x : Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, ‖residual nu T w q x t‖ ^ 2 ≤ R)
    (h : Real.exp ((4 * G + 2 * H + nu) * T) * (size (fun x => u₀ x - w x 0) + 3 * R / nu * T) < 16 * nu ^ 2)
    (hT : (∫ x in {x : Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, ‖u₀ x‖ ^ 2) / (2 * nu ^ 3) < T) :
    ∃ v p, NavierStokesExistenceAndSmoothnessPeriodic nu u₀ 0 v p := by
  sorry

end ClayNavierStokes
