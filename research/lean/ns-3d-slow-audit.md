# Audit of the periodic 3D small-data statement

I found no statement blocker at `work/4079-slow` (`c4dd3db`). The draft in
`lean/LeanBoard/Drafts/NS3DSmall.lean` and the proof in
`lean/LeanBoard/NS3D/SlowFlow.lean` use the same hypotheses and conclusion.
This audit covers the statement and its connection to the estimates and
tests at that commit.

- **Size and constant.** The integral uses the square of the Euclidean
  operator norm of the derivative. `InitialH1.lean` bounds the squared
  sum over the three unit coordinate vectors by three times that quantity
  and accounts for the Fourier derivative factor `(2π)²`. Thus each
  truncated Fourier gradient sum is at most `3ν²/(4π²)`, which is at
  most `π²ν²/52` since `π > 3`. The Galerkin estimate accepts that
  bound with equality. The statement really allows the endpoint `ν²`.
- **Box and integrability.** The box is the whole fundamental cell
  `[0,1)^3`. The derivative is continuous and bounded on its compact
  closure, so the integral cannot qualify through Lean's default value
  for a nonintegrable function.
- **Force and time.** The conclusion is Clay's periodic solution
  predicate with force identically zero. It requires the equation and
  divergence constraint for every spatial point at every nonnegative
  time, smooth velocity and pressure up to time zero, and the specified
  initial velocity at zero.
- **Mean velocity.** Adding a constant vector preserves admissibility
  and the derivative bound. The Fourier gradient sum gives the zero
  mode weight zero. Reader copy should say “small velocity gradient”
  since the hypothesis allows arbitrarily large constant velocities.
- **Nonconstant data.** `SlowFlowTest.lean` exhibits a nonconstant
  periodic shear satisfying the bound at every positive viscosity.
  Its scaling lemma applies to every admissible initial profile.

The code references above are to `c4dd3db`. I compared the declarations
and inspected the proof and test sources at that commit.
