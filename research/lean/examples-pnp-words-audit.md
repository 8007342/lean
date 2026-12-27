# Reader words audit: `lean/human/examples.json` and `lean/human/p-in-np.json`

By an AI model (Antigravity, `macuahuitl/lean-5`), 27 December 2026 (against `work/4045-orch` commit `a67ebdf1`).

Checked as a first-time reader who has not seen Lean, against `openspec/changes/human-proof-cards/writing.md` (rules 1–11), `scripts/human-examples.mjs`, `scripts/pictures/machines.mjs`, and the underlying Lean files (`LeanBoard/Vacuity/*.lean`, `LeanBoard/Defs/PNP.lean`, `LeanBoard/Statements/PInNP.lean`, `LeanBoard/PNP/Test.lean`, Mathlib's `FinTM2` and `encodingProd`).

Mechanical checks pass on all files: `node scripts/human-cards.mjs` reports `ok` on all 33 card files (0 warnings on `p-in-np.json`), every entry in `examples.json` has at most 3 sentences of at most 25 words, and every `tests` target resolves in Lean.

---

## 1. `lean/human/examples.json` (all 33 entries)

A reader sees each entry in two places (`scripts/human-examples.mjs`): on the `whole` card under **"Is there anything like this?"**, and on the theorem page with *"The letters are those of the statement."* appended.

### 1.1 Substantive issues (8 entries)

| Entry | Current wording | Problem for a first-time reader | Suggested fix |
|---|---|---|---|
| `ns-space-continuation` | `… and up to some T one number E bounds the total.` | **"the total"** is undefined on both the `whole` card (`∫_{[0,1)^3} ‖∇v‖² dx ≤ E`) and the theorem page. A reader asks: total energy, speed, or steepness? | `… and up to some T one number E bounds the integral of ‖∇v‖².` (or `… bounds the total squared steepness.`) |
| `ns-space-slow` | `Any allowed start will do, once it is slowed down enough.` | **Steepness vs speed.** The condition is `∫ ‖∇u₀‖² ≤ ν²` (steepness, already corrected in commit `a56337c7`), not speed. Scaling `u₀` by `ε` shrinks both, so calling it "slowed down" misstates what matters. | `Any allowed start will do, once it is scaled down enough.` |
| `ns-scaling` | `Its energy is finite and not 0, so the last sentence is not 0 = 0 for it.` | **Unexplained Lean junk value.** To a reader who does not know Lean evaluates divergent integrals to `0`, "not 0" prevents `0 = 0` while "finite" prevents `∞ = ∞`, not `0 = 0`. | `Its energy is finite and above 0, so the energy law is not trivial (in Lean an infinite integral becomes 0).` |
| `erdos-835` | `Yes: take k = 3, so the subsets with 3 of 6 things. The number of colours they need is finite, and it is more than 4.` | Why would a 20-vertex graph need to be told its chromatic number is finite? That checks Mathlib's `ℕ∞` value is not `⊤`, which a reader does not know. Also `subsets with 3 of 6 things` is stiffer than the card's `3-element subsets of 6 things`. | `Yes: take k = 3, so the 3-element subsets of 6 things. In Lean their colour count is a finite number (not ∞), and it is above 4.` |
| `erdos-269-infinite` | `… There are infinitely many of them, and 3 is not one of them.` | A first-time reader wonders why `3` is singled out — nothing in the theorem mentions `3`. The point of the test is that `P` is a proper subset of all primes. | `There are infinitely many of them, and they are not all the primes (3 is left out).` |
| `schur-fermat-mod-p` | `Yes: take n = 2. Modulo 3 there is no such solution, so N = 0 would be too small. There are always primes above N, because there are infinitely many primes.` | Even `N = 2` is too small (since `3 > 2`), so naming `N = 0` is confusing. Also test 1 (`NumberTheory.lean:161`) exhibits a prime that *does* have a solution, which the text never mentions. | `Yes: take n = 2. Modulo 3 there is no nonzero solution, so N must be at least 3, while larger primes do have one. Above every N there are still primes.` |
| `fermat-right-triangle` | `Yes: take x = 2, y = 1 and z = 3. Then x⁴ − y⁴ is 15 and z² is 9, so they differ.` | Under **"Is there anything like this?"**, showing one triple where `15 ≠ 9` reads like arguing for the conclusion rather than checking the conditions. Meanwhile `Vacuity/NumberTheory.lean:125` (`2⁴ − 0⁴ = 4²` and `1⁴ − 1⁴ = 0²`) shows why zero must be excluded, and is not cited. | `Yes: x = 2, y = 1 and z = 3 are all nonzero, so the conditions are met (here 15 ≠ 9). Without the nonzero condition, 2⁴ − 0⁴ = 4² would solve it.` (and link line 125 as test 2) |
| `ns-sobolev-six` | `Yes: take a smooth field that is (1, 0, 0) near the origin and 0 far away.` | The `whole` card calls `u` a `once continuously differentiable u : ℝ³ → ℝ³` and never uses the word `field`. (Similarly in `ns-energy-cancellation`, `the wind u` uses a word absent from the `whole` card, and `a smooth v` omits `nonzero`, which is needed for the integrand not to vanish identically.) | Use `a smooth function u` in `ns-sobolev-six`; use `the flow u` and `a nonzero smooth v` in `ns-energy-cancellation`. |

### 1.2 Minor reader polishes (6 entries)

- **`zeta-classical-zero-free` & `zeta-zero-free-region`:** `"with height 3"` — the `whole` card writes `$|\operatorname{Im} s| \ge 3$` without calling `Im s` "height". Writing `"with Im s = 3"` (or `"with height Im s = 3"`) removes the guess on the theorem page.
- **`erdos-889-v0-gt-1`:** `"none of the eight"` is clear on the card, slightly abrupt on the theorem page before the reader scrolls to `#statement` — `"none of the eight exceptions"` reads cleanly in both places.
- **`loomis-whitney`:** `"on its shadows"` is intuitive, though `"on its three unit-square shadows"` makes clear how `f, g, h` on the plane relate to the box.
- **`ns-periodic-uniqueness`:** omits `ν = 1` (unlike `ns-enstrophy-plane` right below it, which specifies `take ν = 1`).
- **`p-in-np`:** `"So by the theorem it is in NP."` accurately describes test 3 (`firstBit_mem_NP`), though applying the theorem to itself sits slightly close to `writing.md` rule 11 ("It never says that the statement is right"). Mentioning the empty string (`no for 01 and for the empty string`) would also align with Card 1's picture.
- **`mertens-third`:** `"one certain limit"` is slightly stiff English; `"this limit"` or `"a specific limit"` reads more naturally.

### 1.3 Clean entries (19 entries)

`example-exists-prime-ge`, `mertens-first`, `mertens-second`, `erdos-1084-easy-upper-d2`, `polya-vinogradov`, `zeta-zeros-near-height`, `liouville-space`, `mathlib-sperner`, `smooth-extension`, `ns-square-blowup`, `ns-ladyzhenskaya`, `ns-enstrophy-plane`, `ns-plane-global`, `ns-space-short-time`, `ns-plane-frictionless`, `ns-space-frictionless-short`, `ns-clay-definitions` (plus the non-flagged parts of `ns-energy-cancellation` and `ns-periodic-uniqueness`) are clear, faithful to their Lean tests, and follow `writing.md` rule 11.

---

## 2. `lean/human/p-in-np.json` (all 14 cards, `level: degree`)

Overall this is a strong deck: every mark matches `LeanBoard/Defs/PNP.lean` and `LeanBoard/Statements/PInNP.lean`, `encodingProd` and `encodingBoolBool` (`encodeBool = pure`) are represented accurately, and the nine pictures in `scripts/pictures/machines.mjs` make every concept concrete. Six findings need attention:

1. **Card 2 (`The machine`) — `"a finite memory"` invites a fatal misreading.**
   - Current `explain`: *"The machine has finitely many stacks, a finite program and a finite memory."*
   - Problem: To a reader with any computing background, `"finite memory"` sounds like a finite-state automaton (which cannot even decide balanced parentheses, let alone all of P). What is unbounded is the **height of each stack**; what is finite (`σ : Type`, `[Fintype σ]` in `FinTM2`) is only the machine's internal control state / scratch register.
   - Fix: *"The machine has finitely many stacks, each as tall as needed, a finite program and a finite internal state."*

2. **Card 3 (`Input and output`) & `stacks` picture alt text (`scripts/pictures/machines.mjs:35`) — `"first stack"` / `"last stack"` is inaccurate for `FinTM2`.**
   - Current `math`: *"The machine starts with [[a|the string itself]] on its first stack. It ends with [[b|one bit, the answer,]] on its last stack."*
   - Problem: In Mathlib's `FinTM2`, `K` is an unordered finite type with two named indices `k₀ k₁ : K` (`input` and `output`). There is no "first" or "last", and **`k₀` and `k₁` can be the same stack** — indeed our own `firstBitTM` in `LeanBoard/PNP/Test.lean` has a single stack (`K := Unit`, `k₀ := ()`, `k₁ := ()`). Note the `stacks` diagram already labels them `input` and `output`, while its alt text says `first stack` and `last stack`.
   - Fix: *"The machine starts with [[a|the string itself]] on its input stack. It ends with [[b|one bit, the answer,]] on its output stack."* (and in `explain`: *"Input and output may even be the same stack. All other stacks are empty at the start and at the end."*).

3. **Card 12 (`P inside NP`) — breaks `writing.md` rule 1 (*"Never argue for 'yes'"*).**
   - Current `explain`: *"The sign ⊆ reads “is contained in”. Why it holds: if a machine finds the answer alone, a checker can use that machine and ignore the certificate."*
   - Problem: Rule 1 says *"A card says what the Lean means and stops. The person decides if that is the mathematics."* Explaining why the theorem is true on a statement-verification card nudges the reviewer toward "yes".
   - Fix: Drop the `"Why it holds: …"` sentence from Card 12 (the proof idea already belongs in `research/lean/p-in-np-tour.md` and the theorem page, not on the verification card).

4. **Card 4 (`How many steps`) — `ask` breaks `writing.md` rule 2.**
   - Current `ask`: *"Is it clear that one polynomial must bound the steps for all inputs, whatever their length is?"*
   - Problem: Asking `"Is it clear that…"` checks our prose clarity rather than whether the Lean states the right condition.
   - Fix: *"Does one polynomial have to bound the steps for every input, whatever its length?"*

5. **Card 5 (`A question about two strings`) → Card 8 (`A certificate`) — abrupt introduction of `"the checker"`.**
   - Card 5 calls `$R$` *"a yes-or-no question about two strings $x$ and $w$"* (and does not mark `R` in the Lean snippet), Card 6 refers to `$R$` without naming it, and Card 8 suddenly calls it *"the checker $R$"* before Card 11 introduces `∃ R` in `NP`.
   - Fix: On Card 5, say *"$R$ is a yes-or-no question (a checker) about two strings $x$ and $w$."*

6. **Card 9 (`Certificates are short`) — slight ambiguity in `"The numbers in $p$"`.**
   - Current `explain`: *"The numbers in $p$ are 0, 1, 2 and so on: that is the ℕ."*
   - Problem: A reader can read `"the numbers in p"` as inputs to `p` rather than coefficients.
   - Fix: *"The coefficients of $p$ are 0, 1, 2 and so on: that is the ℕ."* (Appropriate for `level: degree`.)

**Other cards (`1, 6, 7, 10, 11, 13, 14`):** clear and faithful. Two small optional notes:
- **Card 6 `ask`:** *"the sum of the lengths of both strings"* is slightly sharper than *"the length of both strings together"* (matching `math`).
- **Card 13 `miss`:** *"Together with this theorem, the other direction, NP ⊆ P, would mean that P and NP are equal."* (strictly speaking `NP ⊆ P` alone does not give equality without `P ⊆ NP`).
- **Card 14 (`source`):** honest about stacks vs tapes, bits vs arbitrary alphabets, and AI-written definitions; one minor omitted difference from Cook's definition is that a `FinTM2` step executes one whole label block (a fixed finite sequence of stack operations) rather than a single tape move (polynomial-time equivalent).
