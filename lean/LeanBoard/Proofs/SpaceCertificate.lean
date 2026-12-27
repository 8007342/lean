import LeanBoard.Defs.ApproximateFlow
import LeanBoard.Certificate.Theorem

/-!
# An approximate flow as a certificate

The proof is in `LeanBoard/Certificate/Theorem.lean`. The difference of the two flows solves an equation in which the
residual is the force. Below a certain size, friction pays for the part where the difference carries itself along. So
the size grows no faster than the inequality allows, and the exact flow cannot break down before `T`. After `T`, the
theorem on early trouble takes over. `Certificate/Example.lean` applies the method to one start, with numbers.
-/

open Set MeasureTheory LeanBoard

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
    ∃ v p, NavierStokesExistenceAndSmoothnessPeriodic nu u₀ 0 v p :=
  Certificate.certificate_global hnu hu₀ hw hG hH hR h hT

end ClayNavierStokes
