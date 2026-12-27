# Reader's test: Conway's soldiers and Fibonacci Nim

- **Date:** 27 December 2026. **Reader:** Antigravity (Google), as a first-time visitor.
- **Snapshot:** `origin/dev` at `471217d1`.
- **Files reviewed:** `site/p/conway-soldiers/index.html`, `site/p/fibonacci-nim/index.html`, and their cards under `site/human-needed/conway-soldiers/` and `site/human-needed/fibonacci-nim/`.
- **Scope:** Findings only (no site page edited). 7 findings total.

## Findings

### 1. Prose says `2 to 20`, figure shows `2 to 21` (Fibonacci Nim)
- **File:** `site/p/fibonacci-nim/index.html` (line 371, Step 2 `Which piles are lost`; lines 430–431, SVG box `21`)
- **Sentence:** *"A program has played all games from 2 to 20 coins. It found the same: the first player loses only from 2, 3, 5, 8 and 13."*
- **Figure right below (`aria-label` and SVG):** *"The piles from 2 to 21 coins, each with a winning first move. … 20: take 2; 21: no winning move."* (and SVG renders box `21` with `–`).
- **Why unclear / wrong:** A first-time reader immediately notices the text stops at 20 while the chart stops at 21, and wonders whether the Lean program actually checked 21 (`lean/LeanBoard/FibNim/Attack.lean:61` checks `∀ n < 21, 2 ≤ n`, i.e. 2 to 20 only).
- **Suggested fix:** Add one short clause explaining that the chart includes `21` from the theorem (not from the exhaustive program), or align the sentence and chart to the same upper bound.

### 2. "Finite" is omitted from the headline claim (Conway's soldiers)
- **File:** `site/p/conway-soldiers/index.html` (line 3 `<meta>`, line 70 lead, line 240 proof intro; vs. line 1004 Step 7 `What it does not say`)
- **Sentences:**
  - Lead: *"With 20 pegs one can reach the fourth row above the line. No army of pegs, however large, ever reaches the fifth."*
  - Proof intro: *"No army of pegs, however large, ever reaches row 5."*
  - Step 7: *"It is about finite armies. An army without end cannot reach row 5 with finitely many moves either. The proof in Isabelle shows that. Ours does not."*
- **Why unclear / misleading:** A first-time visitor reads *"however large"* as covering infinite armies too, and only learns at the bottom of the page that infinite armies are outside our Lean statement. Meanwhile `site/human-needed/conway-soldiers/index.html` (line 75) already says *"No finite army"*.
- **Suggested fix:** Say *"No finite army of pegs, however large"* in the lead, meta description, and proof intro so they match both Step 7 and the Human Needed card.

### 3. Whole row-0 weight `g²` is stated without derivation (Conway's soldiers)
- **File:** `site/p/conway-soldiers/index.html` (line 887, Step 5 `All squares below the line weigh exactly 1`)
- **Sentence:** *"Row 0 has the square straight under the goal, five steps away, with the weight g⁵. To both sides the weights get smaller and smaller, and the whole row weighs g²."*
- **Why claimed without proof:** The very next sentence writes out the vertical geometric sum (`g² + g³ + g⁴ + ⋯ = g² / (1 - g) = 1`), yet the harder two-sided horizontal sum jumps straight from `g⁵` to `g²` with no intermediate line.
- **Suggested fix:** Add the two-step calculation `g⁵ (1 + 2g + 2g² + ⋯) = g⁵ (1 + g) / (1 - g) = g⁵ (1 + g) / g² = g³ (1 + g) = g²` (using `1 - g = g²` and `g + 1 = g⁻¹`).

### 4. Choice of the positive root `0 < g < 1` is unstated (Conway's soldiers)
- **File:** `site/p/conway-soldiers/index.html` (lines 648–649, Step 3 `A weight for every square`)
- **Sentences:** *"g² + g = 1. This gives g = 0.618…, which is 1 divided by the golden ratio."*
- **Why unclear:** The quadratic equation `g² + g = 1` has two real roots (`0.618…` and `-1.618…`). The page never says we pick the positive root (`0 < g < 1`), even though `g > 0` is needed for leaving out a square in Step 6 to make a finite army *strictly* lighter than `1`, and `g < 1` is needed for the geometric series in Step 5 to converge.
- **Suggested fix:** Write *"Taking the positive solution gives g = 0.618… (between 0 and 1), which is 1 divided by the golden ratio."*

### 5. Main induction lemma `≤ 2k` is stated without its 2-sentence reason (Fibonacci Nim)
- **File:** `site/p/fibonacci-nim/index.html` (lines 591–593, Step 5 `If less is taken, a small part appears`)
- **Sentences:** *"Now the other player takes k coins, fewer than the smallest part. This breaks that part into smaller ones. The proof shows: the smallest part of the new pile is at most 2k. … The picture shows this for a pile of 8. The proof for all Fibonacci numbers goes from the smaller ones to the larger ones."*
- **Why claimed without explanation:** Every other step on the page gives the intuitive core of the argument; Step 5 shows one table for `8` coins and asserts the general `≤ 2k` bound without explaining why the induction step holds.
- **Suggested fix:** Add the two-line sketch: write `F_j = F_{j-1} + F_{j-2}`; if `k ≥ F_{j-2}` then `F_j - k ≤ F_{j-1} ≤ 2 F_{j-2} ≤ 2k`, and if `k < F_{j-2}` then `F_{j-1}` stays untouched and the induction hypothesis applies to `F_{j-2} - k`.

### 6. Non-uniqueness of winning moves is anchored to `∃ J` (Fibonacci Nim card)
- **File:** `site/human-needed/fibonacci-nim/answer/6/index.html` (line 69, `Easy to miss`)
- **Text:** *"Easy to miss: `∃ J` — It is not said that other first moves lose. The claim gives one winning move. It does not say that there is only one."*
- **Why confusing:** The `∃ J` anchor refers to the Zeckendorf split `J`, which *is* unique (as Step 3 of the proof page emphasizes via `split_unique`). The note itself is right about the winning *move* (e.g., from `17 = 13 + 3 + 1`, both taking `1` and taking `4` win), so anchoring it to `∃ J` makes a careful reviewer wonder whether the split can be non-unique.
- **Suggested fix:** Anchor this note to `WinningStart n (Nat.fib m)` (or `∃ m ∈ J`), not `∃ J`, and consider mentioning a small example with two winning moves such as `17` (take `1` or `4`).

### 7. Straight quotes in Step 7 heading and unbridged `"plan"` vs. `strategy` (Fibonacci Nim)
- **File:** `site/p/fibonacci-nim/index.html` (lines 761–769, Step 7 `What "can force a win" means`)
- **Text:** Heading uses straight ASCII quotes (`What &quot;can force a win&quot; means`) while the rest of the site uses curly quotes; the prose describes `σ` as *"an allowed plan"* while the Lean theorem immediately beneath is named `canWin_iff_strategy` with docstring *"a winning strategy"*.
- **Why unclear:** Minor polish, but a reader comparing the prose and Lean box has to guess that *"plan"* in English is the word `strategy` in Lean.
- **Suggested fix:** Switch the heading to curly quotes (`“can force a win”`) and write *"a plan (called a strategy in Lean)"* once in Step 7.
