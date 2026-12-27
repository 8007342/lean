import LeanBoard.Defs.ClayNavierStokes

/-!
# Definitions: an approximate flow, what it misses, and the size of a difference

Trusted: this file's hash is in `lean/statements.lock`. Written for this project, with the words of
`Defs/ClayNavierStokes.lean`, in dimension 3.

A computer cannot store the exact flow. It stores something close to it: a finite sum of waves, for example. This file
says what we ask of such an approximate flow (`IsApprox`), how to measure what is missing in the equation (`residual`),
and how to measure the distance between two flows at one moment (`size` of their difference).

Two limits. Lean's derivative is 0 where a function has none, so `residual` and `size` mean what they should only for
smooth fields; `IsApprox` asks for that. And `derivWithin` is the usual derivative, or the one-sided derivative at the
two ends, only if `0 < T`.
-/

open ContDiff Set InnerProductSpace MeasureTheory
open scoped Laplacian

namespace ClayNavierStokes

/-- `(w, q)` is an approximate flow for the times from 0 to `T`: `w` in the place of the velocity, `q` in the place of
the pressure. **It need not solve the equations of motion.** We ask only for the simple properties, which a finite sum
of waves can have exactly. -/
structure IsApprox (T : ℝ) (w : Space 3 → ℝ → Space 3) (q : Space 3 → ℝ → ℝ) : Prop where
  /-- `w` is smooth in space and time together, up to the times 0 and `T`. -/
  smooth : ContDiffOn ℝ ∞ (fun z : Space 3 × ℝ => w z.1 z.2) (univ ×ˢ Icc 0 T)
  /-- So is `q`. -/
  smooth_q : ContDiffOn ℝ ∞ (fun z : Space 3 × ℝ => q z.1 z.2) (univ ×ˢ Icc 0 T)
  /-- `w` repeats with period 1 in every direction. -/
  periodic : ∀ t ∈ Icc 0 T, IsOnePeriodic (w · t)
  /-- So does `q`. -/
  periodic_q : ∀ t ∈ Icc 0 T, IsOnePeriodic (q · t)
  /-- `w` neither spreads out nor piles up anywhere. -/
  div_free : ∀ t ∈ Icc 0 T, ∀ x, divergence (w · t) x = 0

/-- **What is missing in the equation of motion:** `∂w/∂t + (w · ∇)w - νΔw + ∇q`, at the place `x` and the time `t`. For
an exact flow with the pressure `q` this is 0 everywhere. -/
noncomputable def residual (nu T : ℝ) (w : Space 3 → ℝ → Space 3) (q : Space 3 → ℝ → ℝ) (x : Space 3) (t : ℝ) :
    Space 3 :=
  derivWithin (w x ·) (Icc 0 T) t + fderiv ℝ (w · t) x (w x t) - nu • Δ (w · t) x + gradient (q · t) x

/-- **How large a field is:** the integral over one box of its squared length, plus the integrals of the squared lengths
of its three partial derivatives. (Its square root is called the H¹ norm.) Of a difference `u - w`, it is 0 for two
equal smooth periodic fields, and small when both the fields and their slopes are close on average. -/
noncomputable def size (u : Space 3 → Space 3) : ℝ :=
  (∫ x in {x : Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, ‖u x‖ ^ 2) +
    ∑ i, ∫ x in {x : Space 3 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, ‖fderiv ℝ u x (EuclideanSpace.single i 1)‖ ^ 2

end ClayNavierStokes
