# First-Time Reader Notes: `site/p/reduction-to-p/index.html`

- **Date:** 2026-12-27
- **Reader:** Big Pickle (`macuahuitl/lean-3`), knowing no Lean
- **Source:** `site/p/reduction-to-p/index.html` at `1010e1b1`

The three sentences where I had to stop and re-read, and what I would say instead.

1. > "A quick translator has no time to write an enormous text, so all is well."
   - **Why it is hard:** "Quick" and "enormous" are vague here, and "so all is well" hides the whole point of the proof. A reader does not see *why* the translator's speed limits the friend's input, or that this is the only obstacle to composing the two machines.
   - **Instead:** "Because the translator stops within a polynomial number of steps, it can write down at most a polynomial number of symbols. So the question the friend receives is still only polynomial in the size of the original question, and the friend's polynomial time still applies."

2. > "Then f ( x ) has at most n + c ⋅ p ( n ) symbols."
   - **Why it is hard:** Three symbols (`n`, `c`, `p`) arrive at once with no reminder of what each is, and the leading `n +` is a surprise: why would an *output* start with the *input's* length already counted?
   - **Instead:** "Write `n` for the length of `x`, `p(n)` for the translator's step limit, and `c` for the most symbols it can print in a single step. Over at most `p(n)` steps it prints at most `c ⋅ p(n)` new symbols. The machine also keeps its `n` input symbols on a stack it reuses for output, so the answer can be up to `n + c ⋅ p(n)` symbols long — still a polynomial in `n`."

3. > "A polynomial of a polynomial is a polynomial, so this is one too."
   - **Why it is hard:** The earlier line put `m = n + c ⋅ p(n)` into the friend's bound `q(m)`, giving `q(n + c ⋅ p(n))`. A reader without algebra habits may not see that substituting one polynomial into another is still a polynomial, so the final bound is really one polynomial in `n`.
   - **Instead:** "The friend's limit is `q(m)` with `m = n + c ⋅ p(n)`, which is `q(n + c ⋅ p(n))`. Since `n + c ⋅ p(n)` is a polynomial in `n`, and plugging a polynomial into a polynomial gives another polynomial, the whole run is still bounded by a single polynomial in `n`."

One smaller snag: the legend line "the proof above uses the one below, as Lean records it (30 lemmas). is context, not proof." reads as a broken sentence ("is context, not proof" has no subject); the coloured key before it is doing the work of a missing label. I would write it as a two-item legend: "Solid key: a lemma the proof uses. Dotted key: context, not proof."
