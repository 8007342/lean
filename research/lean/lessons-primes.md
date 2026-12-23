# What seven proofs teach: Mertens, Pólya–Vinogradov and the zeros of zeta

For each page: the key idea, the trick, and what was hard in Lean. Written with the figures for these pages
(`lean/figures/`, made by `tools/figures/`, which compute zeta, its zeros and the prime sums from scratch).

## mertens-first
The key idea is to compute log N! twice: once by Stirling's crude bounds, once as a sum of Λ(d) times the number of multiples of d.
The trick is that dropping the floor costs only Σ Λ(d), which Chebyshev's bound already controls, so the error is linear in N and vanishes after dividing by N.
The fiddly part in Lean was not the main idea but the bookkeeping: separating primes from higher prime powers (the largest file, 78 lines) and passing from whole numbers N to real x.
For new results: an identity that counts the same quantity in two ways, plus a crude bound on the error, often gives an asymptotic with an explicit constant.

## mertens-second
The key idea is partial summation: dividing the terms of the first theorem by log p turns a bounded error R(t) into an integral of R(t)/(t log² t), which converges.
The trick is to prove a Cauchy-type statement (the difference changes by at most 2K/log a after a) and get the limit from completeness, without ever naming its value.
In Lean the summation by parts over primes with a real integral was the work (Tail.lean); the limit itself was a short general lemma.
For new results: when a constant cannot be computed, prove that the error after a is small uniformly and let completeness supply the limit.

## mertens-third
The key idea is to take logarithms: the product becomes a sum, and the sum of 1/p is the second theorem.
The trick is to split log(1 − 1/p) into −1/p plus an error of size at most 2/p², whose sum converges absolutely.
It was the shortest proof here (71 lines) because it only combines the second theorem with a power-series bound; identifying the constant as e^(−γ) is a separate, harder theorem it does not attempt.
For new results: prove existence of a limit first and leave its value for later; the two needs very different tools.

## polya-vinogradov
The key idea is to trade the character for additive waves with a Gauss sum, because geometric sums of waves are bounded however long they run.
The trick is the inequality sin(πx) ≥ 2 min(x, 1 − x), which turns 1/|e(a/q) − 1| into a harmonic sum and gives the log q.
Mathlib already had the Gauss sum identities and |τ| = √q for primitive characters; the work was the geometric sum over an interval of integers and the harmonic estimate.
For new results: a multiplicative object summed over an interval is often best handled by expanding it in additive characters and bounding each one separately.

## zeta-zeros-near-height
The key idea is Jensen's bound: few zeros in a disc if the function is not small at the centre and not huge on the edge.
The trick is to place the centre at 2 + iT, where the Dirichlet series alone keeps |ζ| ≥ 1/3, and to reach left of Re s = 1 with a series of differences a_n(s) that converges for Re s > 0.
The hardest file was the growth bound (Growth.lean, 119 lines): extending the identity 1 + Σ a_n(s) = (s − 1)ζ(s) from Re s > 1 by analytic continuation and bounding it uniformly.
For new results: to count zeros of an analytic function, look for one point where it is provably large and a disc where it is provably moderate.

## zeta-zero-free-region
The key idea is that a zero of zeta near Re s = 1 forces ζ(σ + it) to be small just to the right, while 3 + 4 cos θ + cos 2θ ≥ 0 forces it to be large.
The trick is to move from the zero to σ with the derivative bound (Cauchy's estimate on a small circle), which gives a weak region 1 − c/L⁹; the ninth power is what makes the powers of L balance.
Most of the Lean work was the logarithmic bound for |ζ| near the line (LogBound.lean, 150 lines): splitting the series at N ≈ |t| and comparing only the tail with an integral.
For new results: a positivity identity for a trigonometric polynomial, applied to an Euler product, turns "no zero" into a quantitative lower bound.

## zeta-classical-zero-free
The key idea is to work with −ζ′/ζ instead of ζ, so that the pole and the zero become additive terms 1/(σ − 1) and −1/(σ − β), and the 3–4–1 inequality compares them directly.
The trick is the local lemma: divide out zeros one at a time by Blaschke factors, each of which can only lower the bound for −Re f′/f, and stop because the value at the centre grows by a fixed ratio each time.
The local lemma was the largest single piece (Local.lean, 248 lines); the final step is a linear inequality between about ten quantities, which linarith closes once each is bounded.
For new results: the "four beats three" margin is what gives the 1/log t region; better trigonometric polynomials or better bounds on ζ in the disc improve the constant, not the shape.
