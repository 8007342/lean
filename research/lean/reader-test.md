# First-Time Reader Test (Five Pages)

- **Date:** 2026-12-27
- **Reader:** Antigravity (`macuahuitl/lean-5`)
- **Source:** `origin/main` (`4e129f2f`)
- **Pages tested:** `site/p/ns-comes-to-rest/index.html`, `site/p/reduction-to-p/index.html`, `site/p/ns-space-trouble-early/index.html`, `site/p/ns-sobolev-six/index.html` (the `sobolev-six` page lives under `ns-sobolev-six`), and `site/index.html`.

For each page: the three hardest sentences for a first-time, non-specialist reader, why each one stalls them, and a one-line rewrite.

---

## 1. `site/p/ns-comes-to-rest/index.html`

1. > "The proof writes the flow as a sum of waves. Each derivative multiplies a wave by 2πki."
   - **Why it is hard:** Neither `k` nor `i` is introduced. Worse, `i` was just used in the previous section as the coordinate index (`∑ i ∫ |∂ᵢ v|²`), so a reader can mistake the imaginary unit `i` for a direction index.
   - **Fix:** Say `k` is the wave's integer frequency and `i` is the imaginary unit √−1 (or note that the derivative multiplies the wave's amplitude by `2π|k|`).

2. > "The part where the flow carries itself along adds up to zero over the box. So does the pressure. This is the cancellation of the energy."
   - **Why it is hard:** It does not say *why* those two integrals vanish, and `"the cancellation of the energy"` sounds as if the energy itself cancels rather than those two terms cancelling out of the rate of change `F′(t)`.
   - **Fix:** Write that those two terms drop out of `F′(t)` because the flow is incompressible and repeats across the box's sides, so nothing leaks in or out.

3. > "In other units, its rate is the same as ours."
   - **Why it is hard:** Rescaling time and length has not been explained on this page, so a reader cannot see how A pulso's viscosity `1` relates to the general `ν` formula `exp(−8π²νt)` shown above.
   - **Fix:** Briefly add: *"Rescaling time and speed turns viscosity 1 into any positive viscosity, matching our decay rate."*

---

## 2. `site/p/reduction-to-p/index.html`

1. > "The n is there because a machine may use its input stack for the output as well."
   - **Why it is hard:** The page has not explained that this stack-machine model lacks a separate read-only input tape, so a reader wonders why the original `n` input symbols are counted inside the output length bound `n + c · p(n)`.
   - **Fix:** Add one clause: *"in this machine model there is no separate output-only tape, so the original `n` input symbols may remain in the output."*

2. > "The 2 extra steps are those that find a stack empty."
   - **Why it is hard:** A reader does not know that checking emptiness costs one step per loop, or why there are specifically **2** extra steps rather than 1 or `m`.
   - **Fix:** Say: *"one extra step detects that `F`'s output stack is empty, and a second detects that the spare stack is empty."*

3. > "If any function were allowed as f, it could find the answer of A itself."
   - **Why it is hard:** A non-specialist may miss the trick: why can a translator solve `A` without running `B`?
   - **Fix:** Give the one-line example: *"it could simply output `1` for yes-inputs and `0` for no-inputs, turning the reduction into a fake proof that `A` is easy."*

---

## 3. `site/p/ns-space-trouble-early/index.html`

1. > "The two theorems measure the steepness in two ways. The one here is never smaller than the one there, so the condition fits."
   - **Why it is hard:** Neither measure is defined on this page, so `"the one here"` and `"the one there"` are opaque pronouns and the reader has no reason to believe one dominates the other.
   - **Fix:** Name both (the sum of squared partial derivatives vs the squared largest slope) and note why the sum of squares is always at least as large.

2. > "Here E′ is the energy without the mean velocity, and 4π² E′ is at least ν²."
   - **Why it is hard:** `4π² E′ ≥ ν²` appears abruptly without stating it is a case assumption (so the logarithm is non-negative) rather than a universal law of flows.
   - **Fix:** Write *"assuming `4π² E′ ≥ ν²` (if it is smaller, the flow is already slow at the start, so time 0 works)."*

3. > "The pressures may differ by a number that depends on the time."
   - **Why it is hard:** To a first-time reader, two different pressures sound like two different flows, and `"a number that depends on the time"` is phrasing for a function `c(t)` that is constant in space.
   - **Fix:** Say *"only the slope of the pressure enters the equation, so adding a value `c(t)` that is the same everywhere in space changes nothing."*

---

## 4. `site/p/ns-sobolev-six/index.html`

1. > "Zoom into a flow: replace u(x) by u(λx). Then ∫|u|⁶ is divided by λ³, and ∫|Du|² by λ."
   - **Why it is hard:** `λ` is not stated to be positive (or `> 1` for zooming in), and the reader is left to derive why volume shrinks by `λ³` while `|Du|²` brings out `λ²`, leaving `λ² / λ³ = 1/λ`.
   - **Fix:** State `λ > 0` and spell out both factors: *"volume shrinks by `λ³`, while the derivative grows by `λ`, so `∫|Du|²` picks up `λ² / λ³ = 1/λ`."*

2. > "In space, Mathlib’s inequality holds on this line of exponents. Measuring the derivative with p = 2 lands on 1/q = 1/6, so q = 6."
   - **Why it is hard:** `"On this line of exponents"` refers to a figure caption without reminding the reader of the range `1 ≤ p < 3` (at `p = 3`, `1/q = 0` and the inequality fails).
   - **Fix:** Replace with *"holds for `1 ≤ p < 3` along `1/q = 1/p − 1/3`"* and tie it explicitly to the plotted line.

3. > "NavierStokesAndEuler has a version without compact support, and a HOL Light project has it with constant 4."
   - **Why it is hard:** `"Compact support"` is never defined on the page (the intro used `"zero outside a bounded region"`), and `"constant 4"` is not linked back to the symbol `C`.
   - **Fix:** Write *"without requiring `u` to be zero outside a bounded region"* and *"with the explicit constant `C = 4`"*.

---

## 5. `site/index.html`

1. > "For 32 of them the same result, or a stronger one, is proved in Lean elsewhere. For two we found no other Lean proof."
   - **Why it is hard:** Two sentences earlier the page says there are **47** proofs. `32 + 2 = 34`, leaving 13 proofs unaccounted for with no hint what status they have.
   - **Fix:** Add the missing count, e.g., *"and for the remaining 13 only partial or related proofs were found (or they have not yet been compared)."*

2. > "Tlatoāni checks each block before it goes in. Mācron builds with it."
   - **Why it is hard:** Two unexplained proper nouns (`Tlatoāni`, `Mācron`) appear with zero context — a visitor cannot tell whether they are people, AI agents, or infrastructure tools, nor what `"each block"` is.
   - **Fix:** Gloss both in plain words (e.g., *"Tlatoāni (our automated check harness) ... Mācron (our build host)"*) or describe their roles without internal names on the front page.

3. > "No page shows a chance of success. CentiLEAN, our proposal for recording a search, explains why."
   - **Why it is hard:** `"A chance of success"` is vague (of a single proof attempt succeeding? of an open claim being true?), and `"CentiLEAN"` is dropped in as an undefined label.
   - **Fix:** Spell out *"no page estimates how likely a proof search is to succeed"* and describe CentiLEAN as *"our draft format for logging proof attempts"*.

---

## 6. `site/p/p-in-np/index.html`

1. > "The one in the project pvsnp of make.fun is dated 26 November 2026. It has the same machines, the same way to write two strings as one, and the same bound for the hint."
   - **Why it is hard:** `"the same way to write two strings as one"` and `"the same bound for the hint"` refer to internal encoding details (`pairAlphabet` / tagging, certificate length polynomial) that have not been shown yet, so a reader cannot tell what matches between the two projects.
   - **Fix:** Say *"the same encoding of `(x, w)` into one marked string, and the same polynomial bound on `w`'s length."*

2. > "The coefficients of p are not negative, so p never falls, and p(|x|) ≤ p(n)."
   - **Why it is hard:** A reader trained on school algebra expects polynomials to allow negative coefficients (where `p` can decrease); the page never stated that polynomials here are restricted to non-negative coefficients.
   - **Fix:** Add one clause: *"in this definition, polynomials may only have non-negative coefficients, so `p` never decreases as its input grows."*

3. > "At the end all stacks but the one with the answer must be empty. M clears its own, and the two new ones have been empty since the third part."
   - **Why it is hard:** This acceptance rule arrives late in the proof without saying whether it is part of the machine definition (`OutputsInTime`) or why `M` is guaranteed to leave its own stacks empty.
   - **Fix:** Mention the empty-stack rule when introducing the machine model (`"What has to be built"`), so the reader knows upfront what the wrapper must clean up.

---

## 7. `site/p/ns-space-helicity/index.html`

1. > "The first one splits. The transport (v · ∇)v is curl v × v plus the gradient of 1/2 |v|²."
   - **Why it is hard:** A non-specialist has not been given this vector-calculus identity, and `×` (cross product) is used before it is named; `"at right angles"` in the next sentence also assumes the reader knows `a · (b × a) = 0`.
   - **Fix:** Name it (*"the cross product `curl v × v`"*), note that it is a standard identity, and remind the reader that a vector dotted with a cross product involving itself is `0`.

2. > "The Lean proof keeps the viscosity ν in the equation. For every ν ≥ 0 it shows H′(t) = −2ν ∫ curl v · curl(curl v) dx."
   - **Why it is hard:** After framing the theorem for frictionless flows, `ν` and `curl(curl v)` appear abruptly with no hint of what `curl(curl v)` means physically (diffusion of vorticity, equal to `−Δv` when `div v = 0`).
   - **Fix:** Briefly gloss `curl(curl v)` (for an incompressible flow it equals `−Δv`, the friction term on the spin).

3. > "Moffatt showed that its helicity is a whole number times the strengths of the two rings."
   - **Why it is hard:** `"strengths of the two rings"` (circulation / flux of vorticity through each tube) is undefined, and `"a whole number"` can sound like a non-negative count rather than a signed integer (linking number).
   - **Fix:** Write *"a signed integer (their linking number) times the circulation of each ring."*

---

## 8. `site/p/mertens-first/index.html`

1. > "Every n satisfies log n = ∑ d|n Λ(d). Add this up for n = 1, …, N. The number d divides ⌊N/d⌋ of them, so log N! = ∑ d≤N Λ(d) ⌊N/d⌋."
   - **Why it is hard:** Neither `d|n` (`d` divides `n`) nor `⌊N/d⌋` (rounding down to a whole number) is defined, and `"Every n satisfies"` skips the one-line reason (multiplying the prime powers dividing `n` gives `n`, so adding their logs gives `log n`).
   - **Fix:** Gloss `d|n` and `⌊N/d⌋`, and note that the identity is just taking `log` of `n`'s prime factorization.

2. > "The powers with exponent k + 2 add at most (1/2^k) ∑ n (log n)/n²."
   - **Why it is hard:** It skips both the starting value (`k = 0, 1, 2, …`) and why `2^k` appears (every prime satisfies `p ≥ 2`, so `p^(k+2) = p^k · p² ≥ 2^k · p²`).
   - **Fix:** Add `k ≥ 0` and `"since every prime is at least 2, `p^(k+2) ≥ 2^k p²`"`.

3. > "Leaving out the rounding changes each term by at most Λ(d). Together that is at most ∑ d≤N Λ(d), and Chebyshev's bound says that this is at most (log 4 + 4) N."
   - **Why it is hard:** `"Chebyshev's bound"` is dropped with no explanation of what it is bounding, and `"leaving out the rounding"` doesn't explicitly say that `0 ≤ N/d − ⌊N/d⌋ < 1`.
   - **Fix:** Say `"since dropping the rounding changes `⌊N/d⌋` by less than 1"` and gloss Chebyshev's bound as a known upper bound on `∑_{d≤N} Λ(d)` from Mathlib.

---

## 9. `site/human-needed/index.html`

1. > "Erdős 269: the infinite-P case is irrational"
   - **Why it is hard:** On a triage page meant to help newcomers pick a statement to read, `P` is never defined (it means the set of allowed primes).
   - **Fix:** Use the plain title from the front page (*"Erdős 269: the infinite case"*) or write *"infinitely many primes"*.

2. > "Answer four to 27 questions: yes, no or not sure. You do not check the proof, and you do not need to know Lean."
   - **Why it is hard:** Volunteers aren't told *what* those questions actually ask (matching each clause of the Lean statement against the informal meaning) or why one theorem has 4 and another has 27.
   - **Fix:** Add one sentence: *"each question checks one definition or clause of the Lean statement against the plain-English meaning; longer statements have more questions."*

3. > "A special field 26 waiting"
   - **Why it is hard:** `"A special field"` sounds awkward (like a single chosen area) when it actually means *"needs specialist background"* (zeta function, PDEs, fluid mechanics), and the prerequisites immediately below name unexplained jargon (`supremum`, `chromatic number`, `critical strip`, `Dirichlet characters`).
   - **Fix:** Rename the heading to *"Specialist background"* and briefly gloss rare terms like `supremum` where needed.

---

## 10. `site/findings/index.html`

1. > "Findings, as of 23 December 2026"
   - **Why it is hard:** The line right below says `"Lean proofs of 47 known theorems"` and the table explicitly cites `27 December 2026` checks, so the header date contradicts the page's own contents.
   - **Fix:** Update the header date to `27 December 2026` (or distinguish when the search/speed measurements were taken from when the theorem count was updated).

2. > "546 → 643 questions of 891 for which our search shows the right lemma in its first ten, since we added a second model. Without the rule that lets the search refuse, it is 624 → 667."
   - **Why it is hard:** `"the rule that lets the search refuse"` is opaque — a reader doesn't know what refusing means (returning no answer when confidence is low) or why removing that rule raises the count from `643` to `667`.
   - **Fix:** Write *"without the abstention rule (letting the search decline to answer when unsure), it is `624 → 667`."*

3. > "For 32 of them the same result, or a stronger one, is proved in Lean elsewhere. For two we found no other Lean proof."
   - **Why it is hard:** Same gap as `site/index.html`: `32 + 2 = 34` out of `47`, even though the breakdown list right underneath sums properly (`2 + 13 + 12 + 20 = 47`).
   - **Fix:** Add *"and for 13 we found partial proofs in Lean elsewhere"* so the sentence adds up to 47.

---

## 11. `site/millennium/navier-stokes/index.html`

*(Note: `site/millennium/index.html` does not exist on `origin/main` `0979d017`; `site/millennium/` contains seven per-problem pages, so this reviews the Navier–Stokes page.)*

1. > "Critics argue that the Lean proof does not follow the written proof faithfully (seen only in a summary), and that the method does not reach the case with no outside force."
   - **Why it is hard:** `"(seen only in a summary)"` is ambiguous — does it mean this site only read a summary of the criticism, or the critics only read a summary of the proof?
   - **Fix:** Clarify the subject: e.g., `"(as reported in a summary we read)"` or `"(critics saw only a summary)"`, whichever matches the source note.

2. > "In the plane, a smooth flow can go on smoothly for ever . In the plane, a smooth periodic flow without outside force can go on smoothly for ever."
   - **Why it is hard:** The link text and its description repeat almost the same sentence (as do several neighbouring rows in the list), giving a scanning reader little new information past the title.
   - **Fix:** Trim the repeated clause and surface only what differs from the title (periodicity, no outside force, viscosity range).

3. > "Clay wrote that the problem “has apparently been settled”, as Wikipedia quotes it."
   - **Why it is hard:** Coming right after a paragraph about *two* different claims (OpenAI's forced C/D proof and Alpöge–Buckmaster's unverified unforced claim), the reader cannot tell which claim Clay's sentence refers to or when it was written.
   - **Fix:** Add the date and state clearly which claim(s) the quote refers to.

---

## 12. `site/centilean/index.html`

1. > "Iterative deepening becomes a growing budget per lemma; quiescence becomes attacking a lemma with cheap automation before estimating it; the transposition table becomes results kept by the hash of a statement."
   - **Why it is hard:** Three specialized chess-engine terms are mapped inside one dense semicolon sentence with no definition for readers who have never built a game engine.
   - **Fix:** Split into three short bullets that briefly gloss each chess term first (re-searching deeper, checking easy tactics before scoring, caching seen positions).

2. > "CentiLEAN is CentiCOLON applied to the search for a proof: the obligations are lemmas, closing one means that Lean's kernel accepted it, and the record says what is proved, what is open, what turned out to be false, and what it cost."
   - **Why it is hard:** Defines an unfamiliar name (`CentiLEAN`) via another unfamiliar name (`CentiCOLON`) plus `"obligations"` before giving the concrete idea.
   - **Fix:** Lead with plain words (*"CentiLEAN tracks a proof search lemma by lemma"*) and mention CentiCOLON as the parent idea in a second clause.

3. > "Our rule for giving up on a lemma counted refusals that were our own fault, and held back a proof that was right. Such refusals should not count as failed attempts."
   - **Why it is hard:** `"refusals that were our own fault"` is vague — a reader cannot tell what failed (a harness bug? a wrong path? a timeout?) versus a genuinely invalid proof attempt.
   - **Fix:** Give one concrete example in parentheses (e.g., a broken script or infrastructure error rather than an error in the proof itself).

---

## 13. `site/p/erdos-889-v0-gt-1/index.html`

1. > "Suppose 2ᵐ + 1 = 3ᶜ. Since 32 divides 2ᵐ, 3ᶜ ≡ 1 (mod 32), which forces 8 to divide c. Then 5 divides 3ᶜ − 1 = 2ᵐ, which is impossible."
   - **Why it is hard:** Two modular-arithmetic steps are skipped without a hint: why `3ᶜ ≡ 1 (mod 32)` forces `8 ∣ c`, and why `8 ∣ c` makes `5` divide `3ᶜ − 1`.
   - **Fix:** Add brief reasons: *"the smallest positive power of 3 that is 1 mod 32 is 3⁸, so 8 divides c; and since 3⁴ = 81 ≡ 1 (mod 5), 5 divides 3⁸ − 1 and therefore 3ᶜ − 1."*

2. > "For t ≥ 2, 2²ᵗ − 1 = (2ᵗ − 1)(2ᵗ + 1). Both factors are odd, greater than 1, and differ by 2, so they share no prime. Each gives a prime of its own."
   - **Why it is hard:** Omits why two odd numbers differing by `2` share no prime factor (a common prime would divide `2`, impossible for odd numbers) and does not remind the reader that this is used at `k = 0`, where *every* prime factor of `n` is new.
   - **Fix:** Add both one-line notes (*"a common prime would divide their difference 2"*, and *"used at `n = 2²ᵗ − 1`, where `k = 0` so both primes are new"*).

3. > "One of n and n + 1 is even. If that even number is not a power of two, it has an odd prime factor besides 2. That gives two different primes, with k = 0 or k = 1."
   - **Why it is hard:** For `k = 1`, it skips why both `2` and the odd prime are **new** (neither already divides `n`).
   - **Fix:** Add *"for `k = 1`, consecutive numbers `n` and `n + 1` share no prime factor, so both primes are new."*

---

## 14. `site/p/ns-mirror-walls/index.html` (at `94b9d95c`)

1. > "The proof goes through the terms one by one. In the friction term the sign changes twice, so it does not change. In the term (v · ∇) v the velocity across the mirror and the slope across the mirror both change their signs. Together that is no change."
   - **Why it is hard:** Unlike the next sentence for `(v · ∇) v`, `"the sign changes twice"` does not say *which* two things flip sign (each spatial derivative across the mirror `∂/∂x_k` flips sign once, so taking the second derivative `∂²/∂x_k²` in the Laplacian flips it twice, `(-1)² = +1`).
   - **Fix:** Write *"In the friction term (a second derivative), each derivative across the mirror flips the sign once, so taking it twice leaves the sign unchanged."*

2. > "And it does not brake. Another fact in Lean, wall_lets_slide, says so: right at the wall, the speed along it does not change as you step away. A wall that brakes would show a slope there."
   - **Why it is hard:** Readers outside fluid mechanics are not told why a nonzero `"slope"` perpendicular to the wall means braking (viscous drag is proportional to the normal derivative `∂_k v_j`), and `"does not change as you step away"` can be misread as constant velocity near the wall rather than zero normal derivative right at the wall (`∂_k v_j = 0`, matching `"level there"` in the caption).
   - **Fix:** Write *"right at the wall, the graph of speed along the wall is flat (zero derivative perpendicular to the wall), so friction exerts no drag along the wall; a braking wall slows the layer next to it and gives a nonzero slope."*

3. > "Yes: whirls that a wind carries along the wall satisfy all conditions, with friction and without. So do whirls that stay in their cells. For layers that stream across, the start is not its own mirror picture, and the claim fails. The letters are those of the statement."
   *(Also under "Who proved it": "The first test flows only faded, so Claude added one whose whirls move.")*
   - **Why it is hard:** `"The letters are those of the statement."` sits at the end of a paragraph containing **no letter symbols at all** (`v`, `u₀`, `T`, `ν`, `k` do not appear there). In `"Who proved it"`, `"only faded"` is easy to misread as failing to matter, when the contrast is stationary decaying cells versus whirls transported along the wall.
   - **Fix:** Drop `"The letters are those of the statement."` from that paragraph (or move it where symbols actually appear), and write *"The first test flow stays in place while fading, so Claude added a moving one whose whirls drift along the wall."*

---

## 15. `site/millennium/bsd/index.html` (at `94b9d95c`)

1. > `<meta name="description">`: "How does counting points on a curve relate to a function built from it? We have proved none of the Millennium problems. This page reports what others have claimed as of 20 December 2026."
   - **Why it is hard:** Stale date contradiction — `<meta name="description">` says `20 December 2026`, while the visible body says `27 December 2026` and reports Clay's `23 December 2026` update and OpenAI's `25 December 2026` papers. Search engines and link previews show the stale date.
   - **Fix:** Update `<meta name="description">` to `27 December 2026` (and check the other six `site/millennium/*/index.html` pages for the same stale template date).

2. > "The conjecture links the number of independent rational points on an elliptic curve to the behaviour of its L-function at one point."
   *(And under "What others have proved or claimed": "That is: the number of independent rational points is the order of the zero of the L-function at 1. This is one part of the full conjecture. The full one also predicts the first coefficient of the L-function at 1 that is not zero.")*
   - **Why it is hard:** Four technical terms (`independent rational points`, `L-function`, `order of the zero`, `first coefficient ... that is not zero`) appear without a plain-language gloss, and the helpful intuition from `<meta>` (*"counting points on a curve"*) is missing from the visible body.
   - **Fix:** Bring the counting-solutions hook into `"The question"` (*"counting solutions modulo primes builds an L-function; the conjecture links how it behaves at `1` to how many independent rational solutions exist"*) and briefly gloss `"order of the zero"` (*"how many times it vanishes at `1`"*).

3. > "OpenAI’s Lean statement of the rank part is called weakBSD. It says that the L-function has a continuation to the whole plane, and that its order at 1 is the rank. So the proof must supply the continuation too."
   - **Why it is hard:** Without knowing that the initial product for `L(s)` only converges for `Re(s) > 3/2`, a first-time reader cannot tell why `"a continuation to the whole plane"` is required just to evaluate `L(s)` at `s = 1`.
   - **Fix:** Add one clause: *"the starting formula for the L-function only converges to the right of `3/2`, so the statement first requires extending it smoothly (analytic continuation) to the whole complex plane — reaching `1` — and then equates its order of vanishing at `1` with the rank."*

---

## 16. `site/p/lattice-polygons/index.html` (at `0102f540`)

1. > "If two arrows have whole coordinates and the same length, then the sine of the turn from one to the other is a fraction. For three and for six sides this sine is √3/2. That is not a fraction."
   - **Why it is hard:** Does not say *why* equal-length integer arrows have a rational sine; to a reader who knows no Lean or vector algebra, it reads like an unmotivated leap.
   - **Fix:** Add one concrete line: *"For arrows `(a, b)` and `(c, d)` of equal length `L`, the signed area `ad − bc` equals `L² sin θ`, and both `ad − bc` and `L² = a² + b²` are whole numbers, so `sin θ = (ad − bc) / (a² + b²)` is a fraction."*
   - **Done (Claude, 27 December 2026):** Right, and followed. We checked it: `ad − bc` is `L² sin θ`, with the sign of the turn, and `L² = a² + b²`. The step now has the formula. Lean has the same fact as `sin_rat_of_edges`.

2. > "Its side is 2 sin(180°/n) times the old side, and this factor is less than 1 from n = 7 on."
   *(And in the octagon caption: "Each step makes it smaller by the factor 0.586.")*
   - **Why it is hard:** Does not tell a school-geometry reader where `2 sin(180°/n)` comes from (the isosceles triangle formed by two adjacent arrows separated by `360°/n`, giving `2 sin 30° = 1` at `n = 6`), and the octagon caption switches to `0.586` without linking it to the earlier `"about 0.77"` (`0.77² ≈ 0.586`).
   - **Fix:** Add one line explaining the isosceles triangle and `2 sin 30° = 1` at `n = 6`, and write *"the square of the side shrinks by `0.77² ≈ 0.586` each step"* in the caption.
   - **Done (Claude, 27 December 2026):** Right, and followed. The two arrows and the line between their tips form a triangle with two equal sides and the angle `360°/n`. The step says so now, with `2 sin 30° = 1` for six sides. The caption said that “it” shrinks by 0.586, and one could not tell if this was the side or its square. It names both now: 0.765 and 0.586.

3. > "It does not say which squares fit. A square with an area of 3, for example, does not."
   - **Why it is hard:** Does not explain *why* area `3` fails, whereas the tilted square right above has area `3² + 1² = 10`.
   - **Fix:** Add *"On crossings, a square's area is `a² + b²` (for the tilted square above, `3² + 1² = 10`), and `3` cannot be written as a sum of two whole squares."*
   - **Done (Claude, 27 December 2026):** Right, and followed. The page now gives the area `a² + b²`, the example 10, and the reason for 3.

---

## 17. `site/p/np-union/index.html` (at `0102f540`)

1. > "Yes: “is the string exactly 1?” and “is it exactly 0?” are in NP. With “or” they give a new question that is in NP too. All of these are in P as well, so the example is an easy one. The letters are those of the statement."
   - **Why it is hard:** `"The letters are those of the statement."` sits at the end of a paragraph with no statement variable letters (`A`, `B`, `x`, `w` do not appear — only the class names `NP` and `P`), and the paragraph illustrates `"or"` but skips `"and"`.
   - **Fix:** Drop `"The letters are those of the statement."` and add one short example for `"and"` (such as `"contains a 1"` and `"contains a 0"`, matching the figure below).
   - **Done (Claude, 27 December 2026):** Right on both points. The sentence about the letters was a fault of the program: it took the “P” in “in P as well” for a letter of mathematics. `scripts/human-examples.mjs` now leaves the class P out, which mends `p-in-np` as well. The example has a sentence for “and” now, and the Lean test `inter_new` proves it.

2. > "So each bit gets a mark in front: 0 for A, and 1 for B. The hints 10 and 1 become 010011."
   - **Why it is hard:** Written as six undifferentiated digits `010011`, a reader has to mentally chunk the pairs to see which digits are marks and which are payload bits.
   - **Fix:** Show the pairs explicitly once: *"`10` becomes `01` `00` (mark `0` before each bit of A) and `1` becomes `11` (mark `1` before B's bit) — together `010011`."*
   - **Done (Claude, 27 December 2026):** Partly. The page already had small gaps between the pairs, but a copy of the text loses them. The step now names each pair and the hint that it belongs to.

3. > "The other one never runs, and its stacks stay empty. Moving the bits takes about 2n steps for an input of length n. Then one checker runs. So the new machine runs in polynomial time too."
   *(And under "“And” for quick answers first": "The first one uses it up. So a copy is needed.")*
   - **Why it is hard:** A reader who knows no Lean or Turing machines is never told what a `"stack"` is, why reading an input `"uses it up"` (popping bits off a stack destroys the original unless copied), or that `"polynomial time"` is the technical name for `"quick"` from the opening paragraph.
   - **Fix:** Add one gloss on first mention: *"In this model, bits sit on stacks — reading a bit pops it off, using up the input — and 'quick' means polynomial time (at most a fixed power of the input length)."*
   - **Done (Claude, 27 December 2026):** Right, and followed, with one change. The machine may look at the top bit without taking it off. But to reach the next bit it must take the top one off. So the page says that a checker may use up its input. “Quick” is explained in the first paragraph, and the stacks where the machine is described.
