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

# First-Time Reader Notes: `site/p/p-in-np/index.html`

- **Date:** 2026-12-27
- **Reader:** Big Pickle (`macuahuitl/lean-3`), knowing no Lean
- **Source:** `site/p/p-in-np/index.html` at `1010e1b1`

The three sentences where I had to stop and re-read, and what I would say instead.

1. > "There is also a rule for the end. It is part of what 'the machine gives this answer' means in our definitions. When the machine stops, the answer is on its output stack, and all other stacks are empty."
   - **Why it is hard:** A newcomer expects "gives this answer" to mean just printing the right bit. Making the empty stacks part of the *definition* of answering is a surprise, and the page does not say until the next paragraph why it matters: the checker inherits this finishing rule, so its two extra stacks must be empty at the end too.
   - **Instead:** "In our definitions, answering a question means more than printing the right bit: when the machine stops, only its output stack holds the answer and every other stack must be empty. We assume M obeys this rule, and the checker must obey it as well, so the checker has to clear the two new stacks before it hands back M's answer."

2. > "Lean proves that one step of M is one step of the larger machine. So a run of M with m steps is a run of the larger machine with m steps, and the answer is the same."
   - **Why it is hard:** The second sentence jumps from one step to a whole run of `m` steps without naming the induction that bridges them. A reader who knows no Lean cannot tell whether this is a lemma or a leap, or why the answer is preserved.
   - **Instead:** "First we prove that a single step of M corresponds to a single step of the larger machine, leaving the extra stacks untouched (`embedTM_step`). Repeating that matching step `m` times by induction shows that any run of M of `m` steps becomes a run of the larger machine of `m` steps ending in the corresponding configuration, so the output is unchanged."

3. > "In our definitions the coefficients of such a polynomial are 0, 1, 2, … and never negative. So p never falls when its input grows. As | x | ≤ n , this gives p ( | x | ) ≤ p ( n ) ."
   - **Why it is hard:** Three facts are compressed into one sentence: where `n` came from (the combined length of `x` and `w`), why nonnegative coefficients force monotonicity, and why we bound `p(|x|)` by `p(n)` instead of leaving it alone. Without those, the final bound `2n + 3 + p(n)` looks like a magic substitution.
   - **Instead:** "Write `n = |x| + |w|`, so `|x| ≤ n`. A polynomial whose coefficients are all natural numbers only grows as its input grows, hence `p(|x|) ≤ p(n)`. The checker spends at most `2n + 3` steps clearing `w` and at most `p(|x|)` steps running M, so it stops within `2n + 3 + p(n)` steps — a single polynomial in `n`."

One smaller snag: the legend "A line like this means: the proof above uses the one below, as Lean records it (11 lemmas). A line like this is context, not proof." uses the same words "A line like this" twice, with only a coloured key before each to distinguish them. In plain text the two sentences are indistinguishable. I would write it as a two-item legend: "Solid key: a lemma the proof uses, as Lean records it. Dotted key: context, not proof."
