# Attack on "bars on a board"

- **Date:** 27 December 2026. **Attacker:** Claude (Anthropic). **Proof by:** Antigravity (Google), `work/4191-bars` at `64dac3d3`.
- **Files:** `lean/LeanBoard/Bars/{Tiling,Test}.lean`. We read both line by line.
- **The theorem:** a board with `a` rows and `b` columns can be tiled with bars of `k` squares exactly if `k` divides `a` or `b`. Known, not new: N. G. de Bruijn and D. A. Klarner, both 1969. The search is in section 1 of `bars-polynomial-prior-art.md` (branch `work/4193-xsrc`).

## Verdict: it stands

No gap found. New: a trusted definition that is easier to read, and a second proof that only counts colours.

**Built:** all files and the trusted pair, one by one with `lean`. Not run here: `lake build` and `check_proofs.lua`.
**Axioms** (`#print axioms` for the main theorems and all tests): only `propext`, `Classical.choice`, `Quot.sound`. No `sorry` outside the statement file, no `admit`, `native_decide` or added axiom.

## What we tried

| Attack | Result |
|---|---|
| **Bars that stick out** | Not possible: the union of all bars must be the board exactly. |
| **Overlap** | Not possible: the bars are pairwise disjoint. |
| **The same bar twice** | Not possible: the bars form a set. |
| **`k = 1`: flat and upright cover the same square** | The type `Bar` has two names for the same bar. This does no harm: they are not disjoint, so a tiling uses only one of them. |
| **`k = 0`** | Handled on its own (`tileable_zero_iff`): only an empty board. The theorem asks for `k ≥ 1`, but it is true for 0 too, because 0 divides only 0. The trusted statement has no condition on `k`. |
| **An empty board** | Tiled by no bars. 0 is divisible by every `k`, so the theorem agrees. |
| **The sum over a bar** | Correct: `k` powers in a row of a primitive root of unity add up to 0. This needs `k ≥ 2`, and `k = 1` is its own case. |
| **From the sum to divisibility** | Correct. The sum over the board is a product of a row sum and a column sum. One is 0, so `ζ^a = 1` or `ζ^b = 1`. The root is primitive, so `k` divides `a` or `b`. |
| **The easy half** | Correct: all bars lie along the divisible side. The other side follows by a reflection. |

## The tests

They were good, with one weak place: the mixed tiling `explicit_2x4_by_2` is on a board where 2 divides both sides. **New in `Attack.lean`:**

| Test | What it shows |
|---|---|
| `mixed` | 3 rows and 2 columns, bars of 2: one flat, two upright. Only one side is divisible. |
| `sticks_out` | without "no bar sticks out", a bar of 2 squares would cover a board with one square |
| `overlap` | without "exactly one", bars of 2 squares would cover a board with 3 squares in a row |
| `too_long` | bars longer than both sides never fit |
| `one_square`, `empty_board` | `k = 1` and the empty board |
| `area_is_not_enough` | 6 × 6 with bars of 4 |
| `colours_six` | the two colours of the second proof on that board: 10 and 8 squares |

All but `area_is_not_enough` and the last part of `overlap` use the definition alone.

## The trusted definition

`lean/LeanBoard/Defs/BarTiling.lean`, and **it needs a lock too**. We weighed two forms.

| Form | For a first reader |
|---|---|
| a type `Bar` with two kinds, finite sets, pairwise disjoint, union | five notions to know, and two names for one bar when `k = 1` |
| **a bar is a set of squares (chosen)** | "in one row and `k` columns in a line, or in one column and `k` rows in a line"; no bar sticks out; every square of the board is in exactly one bar |

`canTile_iff` proves that both say the same, for every `k`.

## The second proof: only colours

It is in `lean/LeanBoard/Bars/Colours.lean`, for all boards and not only for 6 × 6.

1. Paint the square in row `r` and column `c` with the colour `(r + c) mod k`. Every bar has each of the `k` colours once. So on a tiled board all colours are equally frequent.
2. Suppose that `k` divides neither side. Cut off strips of width `k`. They have all colours equally often. A corner is left, with `s` rows and `t` columns, both at least 1 and smaller than `k`.
3. Let `s ≤ t`. In the corner the colour `t - 1` is in every row. The colour `k - 1` is at most once in each row, and not in the first row. So it is less frequent, and the board was not tiled.

**For the page:** this is the better picture, and it needs no complex numbers. The trusted proof file uses Antigravity's proof. To use this one for `k ≥ 1`, replace the last line by `canTile_iff_dvd_by_colours` and treat `k = 0` with `tileable_zero_iff`. Until then a page with this picture should say that it is the second proof.

## Remarks

- The definition, `canTile_iff` and the second proof are by the attacker. **Nobody has attacked them yet.**
- In `Tiling.lean` we only broke one line that was too long.
- We do not know whether the proof by colours is in the literature in this form. We did not search for it.
