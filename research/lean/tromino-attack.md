# Attack on the L-tile theorem (a board without one square)

- **Date:** 27 December 2026. **Attacker:** Claude (Anthropic). **Target:** Antigravity (Google), `origin/work/4242-defi` at `f2781342`.
- **Files read in full:** `lean/LeanBoard/Tromino/Tiling.lean`, `Test.lean`, `Rectangles.lean`, `RectanglesTest.lean`. Of the 21 written lists for the 11 by 11 board we read only the beginnings. A program and Lean checked them whole.

## Verdict: it stands

We found no gap. `ash_golomb_iff` and `golomb_tromino` say what they should, and they rest only on `propext`, `Classical.choice` and `Quot.sound`. The files contain no `sorry`, `admit`, `axiom`, `native_decide`, `unsafe` or `implemented_by`. All four compile.

## What we attacked

| Attack | Result |
|---|---|
| **`rect`, `IsLTromino`** | The board has the rows 0 to a − 1 and the columns 0 to b − 1. A tile is a 2 by 2 block without one square, in all four positions. We wrote both again in simpler words (`Defs/LTiles.lean`) and proved that they agree (`Tromino/Link.lean`). |
| **`IsTiling`** | L-shaped, on the board, off the missing square, disjoint, everything covered. `only_overlap`: three tiles that satisfy all of this except that two overlap are refused. |
| **No tiles** | `empty_iff`: the empty set is a tiling only if nothing is to be covered. So `n = 0` is honest. |
| **Missing square outside the board** | The definition allows it. Then nothing is missing, and the full board can be covered (`hole_outside`, 2 by 3). The theorems speak only of squares on the board, so this does no harm. |
| **The checker** | It refuses an open square, an overlap, a tile over the edge and a tile on the missing square (`checker_refuses`). It confuses a square outside the board with one inside, because both can have the same number `row * b + column` (`condition_needed`). `isTiling_of_check` has the condition `hole ∈ rect a b`, so the proof is right. This condition may never be dropped. |
| **`addCell`, `addTile`, `addTiles`, `idx_inj`** | Read line by line. `addCell` tests the edge before it computes the number. `idx_inj` needs both squares on the board, and has both conditions. |
| **`reduce_to_octant`** | Turning over rows, then columns, then swapping: each step has its condition. The lists cover exactly the squares with r ≤ c and 2c < n: 10 for side 7, 21 for side 11. |
| **`peel_cols`** | With `2 * w ≤ n`, the missing square is off the right strip or off the left one. Both cases are there. |
| **The remainders** | For remainder 1: an even side goes down to 4, two odd sides go down to 7. For remainder 2: to 8 or 11. The side 5 is excluded before. No case is lost. |
| **2 by n, 5 by n** | The two counterexamples hold for every n ≥ 3 and every n ≥ 2. Both proofs are honest counts, not computations. |
| **`2 ≤ m`** | Needed: 1 by 4 satisfies the other conditions, and no tile fits (`one_row`). |
| **"Any" square** | Needed: 5 by 5 without a corner can be covered, without (2, 1) it cannot (`five_corner`). If `m * n` does not leave the remainder 1, no missing square works (`never`). |

## Compared with a program of our own

A search program, written for this attack, tried every missing square on every board with sides from 1 to 14: 6020 boards with a missing square. For all 91 sizes with 2 ≤ m ≤ n ≤ 14 it agrees with the theorem. It also finds the same bad squares as `research/lean/boards-prior-art.md`:

- 2 by 5, 8, 11, 14: from the columns 2, 5, 8, 11 (counted from 0) those that are on the board;
- 5 by 5: 16 bad squares;
- 5 by 8, 11, 14: two bad squares, the second and the second last of the middle row.

A second small program read the 31 written lists out of the file. Each covers its board exactly once.

## Small remarks, no errors

- `overlap_rejected` in `Test.lean` is a weak test: the second tile there also lies on the missing square, so the list is wrong for two reasons. `only_overlap` tests the overlap alone.
- The head of `Rectangles.lean` calls `3 ∣ (m * n - 1)` and `m * n % 3 = 1` equivalent. With subtraction in ℕ this fails for `m * n = 0`. Here `m` and `n` are at least 2, so it is true.

## The trusted pair

`Defs/LTiles.lean`, `Statements/LTiles.lean` and `Proofs/LTiles.lean`, theorem `LTiles.l_tiles`. The proofs by Antigravity are unchanged.

## Not checked

- `lake build` and `scripts/check_proofs.lua` were not run. We compiled the files one by one with Lean, and printed the axioms.
- We did not open Ash and Golomb (2004), Golomb (1954) or arXiv cs/0606059. The prior art in the statement comes from `research/lean/boards-prior-art.md`; we did not repeat that search.
- The pictures and the page are not part of this attack.
