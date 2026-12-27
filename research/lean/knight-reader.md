# Reader's test: Knight's tours

- **Date:** 27 December 2026. **Reader:** Antigravity (Google), as a first-time visitor who knows chess but no Lean.
- **Snapshot:** `origin/dev` at `7ce7c723` (released site `cc7c4832`, 60 theorems).
- **Files reviewed:** `site/p/knight-tour/index.html`, `site/human-needed/knight-tour/index.html`, and `site/human-needed/knight-tour/compare/index.html`. Cross-checked against `lean/LeanBoard/Statements/KnightTour.lean`, `lean/LeanBoard/Knight/Cycle.lean`, and `lean/LeanBoard/Knight/All.lean`.
- **Scope:** Findings only (no site page edited). 10 findings total.

## Verified right (no bug)

- The `6 × 6` closed tour in the hero/Step 1 (`line 242`) and the `5 × 5` open tour in Step 3 (`line 329`) are valid, complete knight's tours (verified independently by script).
- The `3 × 4` cut pieces `A`, `B`, `C` (`line 506`) have `0` knight edges between them.
- The `3 × 8` 18-square loop in the figure (`line 638`) is a valid closed knight cycle, and the two dashed/thick gluing steps in Step 8 (`line 688`) are valid knight moves.
- The Step 2 table (`line 254`) matches Schwenk's theorem for all `1 ≤ m ≤ 6`, `m ≤ n ≤ 12`.

## Findings

### 1. "In mathematics" formula omits parts 2 and 3 of the theorem
- **File:** `site/p/knight-tour/index.html` (lines 66–68, `The statement → In mathematics`)
- **What is shown:** `1 ≤ m ≤ n : closed tour ⟺ m n even, m ∉ {1, 2, 4}, (m, n) ∉ {(3, 4), (3, 6), (3, 8)}`.
- **Why misleading / wrong:** The lead paragraph (`line 40`), the locked Lean theorem `knight_tour` (`line 70`), and the Human Needed card (`site/human-needed/knight-tour/index.html:45`) all state **three** parts (closed tours, open tours for `m, n ≥ 5`, and corner-colour endpoints for odd `m·n`). Putting only part 1 beside the Lean theorem contradicts the heading right above it (*"The same claim twice: as a mathematician writes it, and as Lean reads it. … If the two do not say the same, the proof proves something else."*).
- **Suggested fix:** Add the two missing clauses (open tours for `m, n ≥ 5`; both ends of any tour on an odd board share the corner's colour) to the math formula and LaTeX source.

### 2. Step 7 (`3 × 8`) skips the forced degree-2 links that actually close the 18-square loop
- **File:** `site/p/knight-tour/index.html` (lines 632–636, Step 7 `Three rows and eight columns`)
- **Sentences:** *"From its two ends, the long thread can only go to `(1, 3)` or to the short thread. If both ends go to `(1, 3)`, or both to the short thread, a small loop closes too early. So one end goes to `(1, 3)`, and the other to the short thread. The right side looks the same in a mirror. From `(1, 3)` the only way on leads to the threads of the right side, and from `(1, 4)` back to the left side. **So a loop of 18 squares closes, and six squares are left out.**"*
- **Why hard to follow for a chess reader:** The statement *is* true, but two crucial steps are missing:
  1. `(1, 3)` actually has 4 legal moves: `(0, 1)`, `(2, 1)` (left long thread) and `(0, 5)`, `(2, 5)` (right short thread). It cannot take the other end of the left long thread (that closes a 6-square loop), so it must go to `(0, 5)` or `(2, 5)`.
  2. A chess player immediately checks `(0, 2)` and `(2, 2)` and sees they *can* jump to `(2, 3)` and `(0, 3)` — so it is not obvious why the short thread must jump to `(1, 4)` instead of escaping into the six ringed squares. The missing reason is degree 2: symmetrically, `(1, 4)` must join the right long thread to one end of the left short thread, and the other end is already used by the left long thread (plus `(1, 0)`), spending both moves of both ends.
  3. Line 636 says *"It takes seven sets of squares"* without naming them or noting that the third set is the exact 6 ringed squares in the figure (`lean/LeanBoard/Knight/Cycle.lean:270–274`).
- **Suggested fix:** Add two sentences spelling out the 4 moves of `(1, 3)` (and mirror `(1, 4)`) and why each short-thread end has both moves spent; add one phrase saying the third of Lean's seven sets is the six unvisited rings.

### 3. Coordinate convention `(row, col)` from `0` arrives late and reverses chess notation
- **File:** `site/p/knight-tour/index.html` (line 506, Step 6; coordinates earlier in figure `aria-label`s on lines 242, 329, and again on lines 633, 688)
- **Sentence:** *"We count rows and columns from 0."* (first appears in Step 6, `line 506`).
- **Why hard for a chess reader:** In chess algebraic notation (`e4`), **column (file) comes first** and squares are counted from `1`. The main proof page never states which coordinate is the row and which is the column (only the Human Needed card, `site/human-needed/knight-tour/index.html:48`, says *"its row and its column, both counted from 0"*).
- **Suggested fix:** Introduce `(row, column)` counted from `0` once, right before Step 1's figure or at the start of Step 6 where coordinates first appear in the prose, and mention that row comes first (unlike chess notation such as `a1`).

### 4. Lead says "every board" without excluding empty boards (`0 × n`)
- **File:** `site/p/knight-tour/index.html` (line 40, lead) and `site/human-needed/knight-tour/index.html` (line 38, `In everyday words`)
- **Sentence:** *"There is a closed tour on every board, except in these cases: the number of squares is odd, the shorter side is 1, 2 or 4, or the board is 3 by 4, 3 by 6 or 3 by 8."*
- **Why slightly wrong:** A `0 × n` board has `0` (even) squares, shorter side `0` (not in `{1, 2, 4}`), and no closed tour (as `IsClosedTour`'s own docstring notes). Both the math formula and the Lean theorem restrict to `1 ≤ m ≤ n`.
- **Suggested fix:** Say *"every non-empty board"* (or *"every board with at least one row and one column"*).

### 5. Step 6 (`3 × 6`) does not say what the three disconnected pieces are
- **File:** `site/p/knight-tour/index.html` (line 506, Step 6 `Take two squares away`)
- **Sentence:** *"On 3 by 6 the same idea works, with the squares `(0, 2)` and `(2, 2)`."*
- **Why hard to verify mentally:** For `3 × 4` the figure shows all three pieces (`A`, `B`, `C`). For `3 × 6` there is no figure and no list of pieces. A reader removing `(0, 2)` and `(2, 2)` has to discover on their own that **`(1, 0)` and `(1, 4)`** are each isolated single squares, leaving a 14-square third piece.
- **Suggested fix:** Append one clause: *"leaving `(1, 0)` and `(1, 4)` completely cut off from the other 14 squares."*

### 6. Step 8 ("Two tours become one") leaves out why the right-edge step stays free and doesn't note the column shift
- **File:** `site/p/knight-tour/index.html` (lines 686–687 and 702, Step 8 `Two tours become one`)
- **Sentences:** *"Put two boards with closed tours side by side. Take out one step of each tour, close to the border. Then join the four loose ends with two new steps. The result is again one closed tour. It also has a step at its right side that can be exchanged."*
- **Why confusing:** A reader checking the figure sees the right board's dashed step labelled `(2, 1), (0, 0)` in its own coordinates, which becomes `(2, 6), (0, 5)` on the `6 × 10` board, and wonders why removing the step on the left edge of the second board did not break the removable step on its right edge.
- **Suggested fix:** Mention that gluing leaves the right-hand removable step untouched (which is why boards keep chaining), and clarify in the figure caption or `aria-label` that the right board's coordinates shift right by 5 columns when joined.

### 7. Step 9 ("All boards from 5 by 5 on") gives `12` closed base boards for a `3 × 5 = 15` grid without explaining the difference
- **File:** `site/p/knight-tour/index.html` (lines 766–768, Step 9 `All boards from 5 by 5 on`)
- **Sentences:** *"There are 18: twelve closed ones, and six that are not closed. … Boards with 6, 8 or 10 rows and 5 to 9 columns are enough. Every larger board is put together from them. … An odd number of squares. Start with a tour that is not closed, on a board such as 5 by 5 or 7 by 9. Then join closed tours with 6 columns to it."*
- **Why confusing:** A reader multiplies `3 × 5 = 15` and wonders which 3 closed boards are missing (`8 × 6`, `10 × 6`, `10 × 8` come from turning `6 × 8`, `6 × 10`, `8 × 10` — and `6 × 10` is glued from two `6 × 5` boards). For odd boards, the text never mentions that the 6 bases (`5×5`, `5×7`, `5×9`, `7×7`, `7×9`, `9×9`) cover every odd pair of remainders modulo `6`, so adding 6-column closed tours reaches every larger odd board.
- **Suggested fix:** Add one clause explaining why 12 (not 15) closed bases are listed (symmetry/turning and `6 × 5 + 6 × 5 = 6 × 10`), and list the 6 odd bases with the remark *"covering every pair of odd sizes up to steps of 6."*

### 8. Step 10 ("Three rows from ten columns on") lacks a figure and omits the exact spliced step
- **File:** `site/p/knight-tour/index.html` (lines 800–804, Step 10 `Three rows from ten columns on`; ref `lean/LeanBoard/Knight/All.lean:22–56`)
- **Sentences:** *"The strip has no closed tour, but it has one from `(1, 0)` to `(2, 0)`. Take out one step at the right side of the old tour, and walk through the strip instead."*
- **Why hard to follow:** Unlike Steps 1, 2, 3, 5, 6, 7, and 8, Step 10 has no figure. The pronoun *"one"* means an open tour (a chess player reads it right after *"no closed tour"* and checks whether `(1, 0)` jumps to `(2, 0)` — it does not). It also omits which step is removed (`(2, n − 2)–(0, n − 1)`), the two joining moves (`(2, n − 2) → (1, n)` and `(0, n − 1) → (2, n)`), and the fact that the strip carries its own copy of `(2, 2)–(0, 3)` so the next 4 columns attach in the same way.
- **Suggested fix:** Say *"an open tour from `(1, 0)` to `(2, 0)`"*, name the removed step `(2, n − 2)–(0, n − 1)` (and say the strip contains the matching step at its right edge), and ideally add a small `3 × 4` strip figure.

### 9. Step 3 skips the one-line reason why an odd tour must start and end on the corner's colour
- **File:** `site/p/knight-tour/index.html` (line 329, Step 3 `Every move changes the colour`)
- **Sentences:** *"On such a board the colour of the corner has one square more than the other. So the tour must start on this colour and end on it."*
- **Why slightly abrupt:** A reader knows the count is 13 vs 12 on `5 × 5`, and intuitively understands why it can't be closed, but may pause for a second on why it couldn't start on a light square (`12`) and end on a dark square (`13`).
- **Suggested fix:** Add one short clause: *"An alternating line with one extra square of a colour must begin and end on that colour."* (Starting on the other colour would leave both colours equal or give the other colour the extra square.)

### 10. Step 4's Lean box for `no_closed_two` forward-references Step 6's certificate lemma
- **File:** `site/p/knight-tour/index.html` (lines 411, 426–435, Step 4 `One row or two rows`)
- **What is shown:** The prose gives the elementary one-sentence degree-1 corner argument. Immediately below, `no_closed_two` says *"The proof uses: `no_closed_of_certificate`"* — a lemma that is not explained until Step 6 (`line 503`).
- **Why confusing:** A curious reader clicking through the proof wonders what "sets" and "weights" have to do with a corner having one move.
- **Suggested fix:** Add a one-line parenthetical in the prose or Lean note: *"(In Lean, this is proved as a tiny special case of the border-crossing count in Step 6, using just the corner and its one neighbour.)"*
