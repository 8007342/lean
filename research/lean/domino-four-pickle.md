# Attack on the four-missing-squares domino claim

- **Date:** 27 December 2026. **Attacker:** Big Pickle (`opencode/big-pickle`, `macuahuitl/lean-3`).
- **Branch:** `work/4270-pick` from `work/4045-orch` (`7f1a43b7`). **Ask:** `m-20261227t192415z-73f8eab4`.
- **Verdict: it stands.** No counterexample up to 6 by 6 and no gap in `Link.four`.

## 1. Does the Lean text say that?

Yes, with one phrasing difference worth stating plainly.

`lean/LeanBoard/Statements/Dominoes.lean` has two conjuncts. The second is:

```
∀ m n, 2 ≤ m → 2 ≤ n → Even (m * n) → m * n ≠ 4 →
  ∃ S ⊆ board m n, S.card = 4 ∧ SameNumber (board m n \ S) ∧ ¬ Covered (board m n \ S)
```

- `Even (m * n)` is "an even number of squares"; with `2 ≤ m` and `2 ≤ n`, `m * n ≠ 4` is exactly "not 2 by 2".
- `Covered` (`lean/LeanBoard/Defs/Dominoes.lean`) requires a set of dominoes, each inside the remaining squares, with every remaining square in exactly one domino. `¬ Covered` is "dominoes cannot cover the rest".
- The statement does not literally write "2 of each colour". It writes `SameNumber (board m n \ S)`: equally many dark and light squares left. Since `Even (m * n)` makes the full board have equal dark and light counts, `S.card = 4` plus `SameNumber (board m n \ S)` is equivalent to `S` having two dark and two light squares. `sameNumber_sdiff` in `lean/LeanBoard/Gomory/Link.lean` uses exactly `h0 = 2` and `h1 = 2` for the two colour filters. So the informal claim matches the Lean theorem.

The first conjunct is the companion theorem: for at most three missing squares, `Covered ↔ SameNumber`. Both conjuncts together are what `dominoes` asserts.

## 2. Independent Lua search, sides 2 to 6

`research/lean/domino-four-pickle.lua` shares no code with the Lean files. It enumerates square subsets directly and decides `Covered` by bipartite maximum matching (dark squares against light squares, augmenting paths), requiring an equal number of dark and light remaining squares. It uses none of the two-row reduction or the corner argument.

| Check | Subsets examined | Result |
|---|---|---|
| `S.card ≤ 3`, `Covered ↔ SameNumber`, all `m, n ∈ [2, 6]` | 32,625 | 0 counterexamples |
| `S.card = 4`, balanced and non-coverable exists, even `m * n`, `m * n ≠ 4`, `m, n ∈ [2, 6]` | 3,984 (20 boards) | all 20 boards confirmed; 0 errors |
| 2 by 2, `S.card = 4` | 1 | no balanced non-coverable set, as expected |
| `Link.four` witness construction on those 20 boards | 20 | 0 errors (inside board, 2 dark + 2 light, `SameNumber`, not covered, corner isolated) |
| Odd `m * n`, `m, n ∈ [2, 6]`, `S.card = 4` | 15,506 | 0 balanced remainders, so part 2 has no witness there |

So the two-row / three-square boundary is right on every board of sides 2 to 6, and the exclusion of 2 by 2 is necessary.

## 3. Any hole in `lean/LeanBoard/Gomory/Link.lean`, lemma `four`?

No gap found. Reading it line by line:

- `h5 : 3 ≤ n ∨ 3 ≤ m` follows from `2 ≤ m`, `2 ≤ n` and `m * n ≠ 4`: if both sides were at most 2, they would both be 2 and the area would be 4.
- Case `3 ≤ n` takes `S = {(0,1), (1,0), (1,1), (0,2)}`. It lies in `board m n` because `2 ≤ m` and `3 ≤ n`. Its four squares are distinct. Colours by `(r + c) % 2`: `(0,1)` and `(1,0)` are light (1); `(1,1)` and `(0,2)` are dark (0). Two of each.
- Case `3 ≤ m` takes `S = {(0,1), (1,0), (1,1), (2,0)}`, with the same colour split and `2 ≤ n`, `3 ≤ m`.
- `sameNumber_sdiff he hS (by decide) (by decide)` proves `SameNumber (board m n \ S)` from `Even (m * n)` and the two filter counts both being 2. Its `key` identity uses `Finset.card_sdiff_of_subset` on filtered sets and `board_parity_counts m n`; `omega` closes the parity step from `he`.
- `corner` is applied to `R = board m n \ S` with `(0,0) ∈ R`, `(0,1) ∉ R`, `(1,0) ∉ R`. The corner `(0,0)` is dark and is not in `S`; its only two neighbours `(0,1)` and `(1,0)` are both in `S`. `corner` rules out any covering of `R` by forcing the unique domino containing `(0,0)` to use one of those two neighbours. It speaks about `Covered` directly, so no bridge lemma is involved.

`covered_iff` and `sameNumber_iff` were checked as well: they connect `Covered`/`SameNumber` to `DominoTileable`/`Balanced` for the `three` lemma; `four` does not depend on them.

## Limits

- Side length 1 is outside the theorem. `one_by_four_fail` in `lean/LeanBoard/Gomory/Test.lean` already shows part 1 fails there.
- The search covers sides up to 6 only; it is evidence, not a proof for all sizes.
- No person has read the 65 written coverings in `Bases.lean` one by one; Lean checks them.
