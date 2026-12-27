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
