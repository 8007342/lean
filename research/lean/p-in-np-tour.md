# A machine-level tour of the proof that P is contained in NP

This note explains `P_subset_NP`. The definitions are in `lean/LeanBoard/Defs/PNP.lean`,
the machine in `lean/LeanBoard/PNP/Wrapper.lean`, the last step in
`lean/LeanBoard/PNP/Inclusion.lean`. It proves an inclusion for these definitions; it does not prove that P
and NP are different or equal.

## What the two definitions ask for

A language here is a function that answers true or false on a finite list of
bits. In P, one deterministic machine reads the input and returns that answer
in a number of steps bounded by a polynomial in the input length.

In NP, a verifier reads an input together with a proposed certificate. Its
running time is polynomial, and its certificate length is bounded by a
polynomial in the input length. A language is in NP when a certificate makes
the verifier accept exactly the inputs in the language.

## Turning a P machine into a verifier

Take any language L in P and let M be its polynomial-time decider. Define the
verifier R on a pair (x, w) to return L(x), without looking at w. It can reuse
M, but M expects just x while the verifier receives a pair.

The pair encoding is a list of tagged bits: bits belonging to x carry a left
tag, and bits belonging to w carry a right tag. The wrapper machine performs
these steps:

1. Move the left-tagged bits, one by one, onto an auxiliary stack. The first bit
   goes in first and ends up at the bottom, so they lie there in reversed order.
2. Discard the right-tagged part of the input.
3. Move the saved bits onto the input stack of M. This reverses them a second time,
   so the first bit is on top again, as M expects.
4. Transfer control to M and return its output.

The wrapper uses separate states and stacks from M, so the two programs do not
overwrite one another's bookkeeping. The wrapper's starting and finishing
configurations are proved explicitly in `pairWrapperRun` and
`pairTM_outputsInTime`.

If n is the length of the encoded pair, the preprocessing takes at most
`2 * n + 3` steps. Since n is the sum of the lengths of x and w, `|x| <= n`.
The decider's polynomial has natural coefficients, so its evaluation is
monotone: its time bound at `|x|` is no larger than at n. The combined
verifier therefore has a polynomial bound `2 * n + 3 + p(n)`.

## Why the empty certificate is enough

Choose the zero polynomial as the certificate-length bound. A list has length
at most zero exactly when it is empty, so the only allowed certificate is `[]`.
The verifier ignores that certificate and returns the same answer as M:

- If L(x) is true, the empty certificate is accepted.
- If any certificate is accepted, the verifier's answer is L(x), so L(x) is
  true.

This supplies the verifier, the certificate bound, and the required
acceptance-equivalence for every language in P. It establishes `P ⊆ NP` for
these definitions only. Whether P and NP are equal is not settled, and this says nothing about it.
