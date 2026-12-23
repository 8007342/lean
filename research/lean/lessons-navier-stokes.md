# What seven Navier–Stokes proofs teach

For each page: the key idea, the trick, and what was hard in Lean. Written with the figures for these pages
(`lean/figures/ns-*.html`, made by `tools/figures/ns-*.lua`, which solve the equations or integrate the fields they draw).

## ns-square-blowup
The key idea is to change the unknown: 1/u turns the nonlinear equation u′ = u² into the linear one (1/u)′ = −1.
The trick is to prove positivity first (u never decreases, so 1/u is defined), and only then to show that 1/u + t has derivative 0 and is constant.
In Lean the whole proof is 89 lines; the care goes into the interval [0, T) and the derivative at its left end, not into the algebra.
For new results: a blow-up time often comes from a quantity that must stay positive but falls at a rate bounded below.

## ns-scaling
The key idea is that a symmetry of an equation is checked term by term: each derivative in space brings out ℓ, a derivative in time ℓ², and all four terms end up with ℓ³.
The trick in Lean was to prove two small chain rules once, for the Laplacian and the gradient of x ↦ f(ℓx), through Mathlib's iterated derivative of a composition with a scalar multiple.
The energy law ℓ^(2−n) is a change of variables; it says the energy is a fixed quantity in the plane and a weakening one in space, which is the heart of why dimension 3 is hard.
For new results: compute how every known bound scales before trying to prove it; a bound that does not have the scaling of the equation cannot close an argument.
The two sanity checks (rest is a solution, x ↦ x is not) are cheap and catch a definition that is accidentally vacuous.

## ns-energy-cancellation
The key idea is that (u·∇)v paired with v is half the derivative of |v|² along u, and integration by parts moves that derivative onto u, where it becomes the divergence.
The trick is to integrate by parts one coordinate at a time and sum: the boundary terms vanish because v has compact support, and the sum of the derivatives of u is exactly div u = 0.
In Lean (74 lines) the work was to state integration by parts for each coordinate with integrable products, which compact support gives for free.
For new results: before estimating a nonlinear term, check whether it is a total derivative after pairing with the unknown; such a cancellation removes the term from every energy estimate.

## ns-periodic-uniqueness
The key idea is the energy method: the energy of the difference of two solutions satisfies E′ ≤ 2ME with E(0) = 0, and Grönwall's inequality forces E = 0.
The tricks are three zero integrals over one box (pressure does no work, transport does no work, viscosity only removes energy), all coming from one lemma: the integral of a derivative of a periodic function over a period is 0.
The hard part in Lean was not the inequality but its justification: differentiating the energy under the integral (IntegralFDeriv.lean, 96 lines), the one-sided derivative at time 0, and a bound M on the gradient obtained from compactness of a box times a time interval.
For new results: uniqueness for an evolution equation usually reduces to one differential inequality for a well-chosen energy; the effort is in the regularity that allows differentiating it.
The pressure is fixed only up to a function of time, so a uniqueness statement must be about the velocity.

## ns-enstrophy-plane
The key idea is to take the curl of the equation: the pressure disappears, and in the plane the vorticity is only carried and diffused, because the stretching term (ω·∇)v needs a third direction.
The trick is to reuse the uniqueness machinery: once the vorticity equation is known, the enstrophy estimate is the same pair of zero integrals (transport and viscosity) as the energy estimate.
In Lean the hard part was the calculus in coordinates (Curl.lean, 154 lines): commuting second partial derivatives, and exchanging the space and time derivatives of a field that is smooth only on the half-space t ≥ 0 (Equation.lean).
For new results: look for a quantity whose equation has no source term in the given geometry; a structural zero (here, no stretching in 2D) is worth more than any estimate.
The figure shows the contrast: a stretched tube in space doubles its vorticity, while a vortex in the plane only spreads out and its enstrophy halves each time t doubles.

## ns-clay-definitions
The key idea is that a formal statement of an open problem needs tests: simple flows that must be solutions, and simple flows that must not be.
The trick is the example v = tc with pressure −c·x: it satisfies the equations with no force, so a definition that allows non-repeating pressure in a box would let a fluid at rest start moving by itself.
In Lean the tests are short; the work was to choose them so that each one fails for a specific plausible mistake in the definition.
For new results: when copying a statement into Lean, prove a few small consequences that a wrong definition would break, before trying the theorem itself.

## ns-ladyzhenskaya
The key idea is to apply a known inequality to a cleverly chosen function: the Sobolev inequality in the plane, for f = |u|², whose derivative is at most 2|u||Du|.
The trick is that after Cauchy–Schwarz both sides scale the same way in the plane, so one constant works at every scale; in space the same argument gives an inequality with other exponents.
In Lean (80 lines) the choice of |u|² rather than |u| matters: |u|² is smooth, and its derivative is 2⟨u, Du·⟩, bounded through the inner product. The rest was moving between ordinary integrals and the extended-real integrals in which Mathlib states the Sobolev and Hölder inequalities, with compact support giving integrability.
For new results: before looking for a new inequality, check its scaling in the dimension at hand; if the scaling matches an existing one, apply that one to a power or a product of the unknown.
