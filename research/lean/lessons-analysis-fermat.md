# What six proofs teach: Fermat's right triangle and five neighbours

For each page: the key idea, the trick, and what was hard in Lean. Written with the figures for these pages
(`lean/figures/`, made by `tools/figures/`).

## fermat-right-triangle
The key idea is infinite descent: from one solution of x⁴ − y⁴ = z², build another with a smaller |x|.
In Lean the descent is a strong induction on the natural number |x|, so each case only has to return a smaller solution with the same shape.
The trick is to read the equation as a Pythagorean triple twice, and to use that coprime numbers whose product is a square are squares themselves.
The even case was the hard part (117 lines against 31 for the odd case): it needs two parametrisations, a parity split, and a careful bound |r| ≤ p < |x|.
For new results: when a Diophantine equation has a homogeneous form, look for a map back into the same equation that lowers a size, and make "coprime first" its own lemma.

## loomis-whitney
The key idea is to integrate one variable at a time and apply Cauchy–Schwarz twice, so each factor ends up depending on fewer variables.
The trick is the helper k(x, y) = ∫ g(y, z) h(x, z) dz, whose bound splits into a function of y times a function of x.
Working with values in [0, ∞] (lintegral) removed every integrability side condition; what remained was measurability of curried functions and rewriting the volume on ℝ² as a product.
For new results: inequalities between integrals over a space and over its shadows often come from Hölder in one coordinate at a time.

## liouville-space
The key idea is to count powers of the radius: a bounded function grows like Rⁿ in L², each derivative loses two powers, and a harmonic function growing slower than the volume is zero.
The trick is the Caccioppoli inequality from one integration by parts with a cut-off φ², which avoids mean-value formulas entirely.
The hard parts in Lean were a cut-off for every R ≥ 1 with one constant L in |∇φ|² ≤ L/R², and Harm.eq_zero_of_growth, an induction on the number of derivative steps needed to push the exponent below 0.
For new results: a growth exponent that strictly drops under an operation, plus a rigidity result below a threshold, is a reusable pattern.

## smooth-extension
The key idea is Borel's lemma: any sequence can be the derivatives at a point of a smooth function.
The trick is to cut each Taylor term off at a scale 1/M chosen per term, so its lower derivatives are at most 2⁻ⁿ and every derived series converges.
In Lean the term construction (83 lines) and the gluing at a point (59 lines) carried the work; the final theorem is a few lines once term-by-term differentiation is available.
For new results: when a formal series need not converge, make each term small by shrinking its support while keeping its jet at the point.

## ns-sobolev-six
The key idea is that Mathlib already has the Gagliardo–Nirenberg–Sobolev inequality; the exponent 6 follows from 1/q = 1/p − 1/3 with p = 2.
The trick, for checking any such inequality, is scaling: replacing u(x) by u(λx) must change both sides by the same power of λ, which fixes the exponent.
What was hard in Lean was only translation: from eLpNorm in [0, ∞] to real integrals, and rpow powers back to natural powers.
For new results: first ask whether Mathlib has the general statement, and do the scaling count before trying to prove an inequality.

## example-exists-prime-ge
The proof is one line, Nat.exists_infinite_primes from Mathlib.
It teaches nothing new mathematically; it checks that the toolchain, the cache and the checker accept an honest proof.
For new results: search Mathlib for the exact statement before writing any proof.
