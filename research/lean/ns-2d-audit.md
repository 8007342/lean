# C5 audit of periodic 2D Navier–Stokes

**Verdict.** No statement blocker found at `d4fdb06`. The theorem is the two-dimensional instance of the formula used for `ClayB`, with arbitrary smooth, divergence-free, unit-periodic initial velocity, arbitrary positive viscosity, and zero force. There is a single pair of fields for the whole half-line, with the PDE and divergence condition pointwise, the prescribed trace at zero, joint smoothness of both fields, and spatial periodicity of both. No mean-zero, small-data, or finite-time restriction appears in the hypotheses. Pressure is determined only up to spatial constants that can depend on time. The separate velocity uniqueness result cited in the story has the same solution predicate and accepts positive viscosity by weakening it to nonnegative viscosity.

- **Vacuity.** The existing shear test gives a nonconstant admissible initial field. The probe below also transports its two different values to the solution trace, ruling out a spatially constant witness at time zero. The positive viscosity in that test is explicit. The conclusion is an existence statement about a flow and does not require the flow to depend nontrivially on time.
- **Derivatives.** Joint smoothness restricts to smooth spatial slices on all of Euclidean space at every nonnegative time. This supplies the first and second spatial derivatives used for the advection, divergence, Laplacian and pressure gradient. Time slices are smooth on the half-line. The probe checks existence of the time derivative and uniqueness of the within derivative at zero. The reconstruction directly rewrites its termwise time derivative using `uniqueDiffOn_Ici`.
- **Infinite sums.** The compactness proof obtains actual summability by bounding all finite partial sums before passing to Sobolev norms. For the nonlinear convolution it proves summable domination before exchanging the limit and sum. Reconstruction uses rapid decay to prove summability of the Fourier series and convolution terms. The denominator in the pressure multiplier is nonzero for a nonzero frequency. At zero the multiplier gives zero, which fixes the pressure mean and is consistent with the trivial pressure gradient for that mode.
- **Story correction.** Section 3, rung 2, describes a fixed low/high cutoff and Cauchy–Schwarz. The implemented `trilinear_le` orders the two interacting frequencies by their sup norm, applies a pointwise weighted Young inequality, and sums an inverse radial weight over a box whose radius is the larger frequency. The shell count gives the factor used to absorb dissipation. The displayed differential inequality matches `galerkin_H2_deriv` in substance, with the homogeneous weight `freqNormSq k ^ 2` for the differentiated sum. Also, the finite (H^1) energy has a contribution from the mean mode. Diffusion gives no control of that mode by itself, so a bound for the inhomogeneous time-integrated norm must use the energy estimate over the finite time interval as well.

Reviewed sources are [Global.lean](../../lean/LeanBoard/NS2D/Global.lean), [ClayNavierStokes.lean](../../lean/LeanBoard/Defs/ClayNavierStokes.lean), [Compactness.lean](../../lean/LeanBoard/NS2D/Compactness.lean), [Reconstruct.lean](../../lean/LeanBoard/NS2D/Reconstruct.lean), [AprioriH2.lean](../../lean/LeanBoard/NS2D/AprioriH2.lean), and the [proof story](ns-2d-story.md).

## Lean probes

Run the block with `lake env lean C5AuditProbe.lean` from `lean/` after building `LeanBoard.NS2D.GlobalTest`. The probes passed. Lean reported `propext`, `Classical.choice`, and `Quot.sound` for the existence theorem.

```lean
import LeanBoard.NS2D.GlobalTest

open ContDiff ClayNavierStokes LeanBoard.NS2D LeanBoard.NS2D.GlobalTest Set

#print axioms ns2d_global_regularity

-- In particular, the conclusion cannot use a spatially constant velocity at t = 0.
example : ∃ v p, NavierStokesExistenceAndSmoothnessPeriodic 1 shear 0 v p ∧
    v 0 0 ≠ v (EuclideanSpace.single 1 (1 / 4)) 0 := by
  obtain ⟨v, p, h⟩ := ns2d_global_regularity one_pos shear_ok
  exact ⟨v, p, h, by simpa only [h.initial_condition] using shear_not_const⟩

-- The time derivative at the boundary has a genuine one-sided witness.
example {nu : ℝ} {u f v p} (h : NavierStokesExistenceAndSmoothnessPeriodic
    (n := 2) nu u f v p) (x : Space 2) :
    HasDerivWithinAt (v x ·) (derivWithin (v x ·) (Ici 0) 0) (Ici 0) 0 := by
  have hs : ContDiffOn ℝ ∞ (fun t : ℝ => v x t) (Ici 0) :=
    h.velocity_smooth.comp (f := fun t : ℝ => (x, t)) (by fun_prop)
      (fun _ ht => ⟨mem_univ x, ht⟩)
  exact (hs.differentiableOn (by simp) 0 (by simp)).hasDerivWithinAt

example : UniqueDiffWithinAt ℝ (Ici (0 : ℝ)) 0 :=
  uniqueDiffOn_Ici 0 0 (by simp)
```
