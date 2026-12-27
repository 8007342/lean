# Attack: dominoes, four missing squares (Link.lean) and part 2 of Statements/Dominoes.lean

Attacker: Antigravity (lean-5). Target: `origin/work/4266-nrel` at `49e05bc8d`
(`lean/LeanBoard/Gomory/Link.lean`: `corner`, `sameNumber_sdiff`, `four`; `lean/LeanBoard/Statements/Dominoes.lean`).

## Verdict: SOUND. No gap found.

1. **Builds.** `lake build LeanBoard.Gomory.Link` (6678 jobs) green on `49e05bc8d`.
   `#print axioms` for `four`, `three`, `corner`, `sameNumber_sdiff`: only `propext, Classical.choice, Quot.sound`.
2. **The trusted statement is literally the pair `three` + `four`.** A scratch file proved
   `Dominoes.dominoes`'s exact type from `⟨fun .. => Link.three .., fun .. => Link.four ..⟩` with no coercions.
   (`Link` states its lemmas over `Dominoes.board`; `Gomory.board` is the same term, so the link is by `rfl`.)
3. **Lemma `four`, by hand.** `n ≥ 3`: S = {(0,1),(1,0),(1,1),(0,2)}; else (`n = 2`, so `m ≥ 3`):
   S = {(0,1),(1,0),(1,1),(2,0)}. Both: 4 distinct squares inside the board; colours of S are 1,1,0,0 so two dark, two
   light; corner (0,0) stays, its two neighbours are gone, so `corner` applies. The case split `3 ≤ n ∨ 3 ≤ m` is complete:
   if both are `≤ 2` with `2 ≤ m, n` then `m = n = 2`, excluded by `m * n ≠ 4`.
4. **Independent search.** A Lua backtracking tiler on every board `2 ≤ m, n ≤ 9` with `m·n` even and `≠ 4`:
   the chosen S has equal dark/light counts left and the rest is not tileable, 0 failures. (Hand check, 2 by 3: left
   are (0,0) and (1,2), colours 0 and 1, not neighbours.)
5. **Hostile checks in Lean.** `Covered ∅` holds; `Covered {(0,0)}` fails (a gap square cannot be covered);
   `four` instantiates at 2 by 3, 3 by 2 and 4 by 4.
6. **`sameNumber_sdiff`.** Uses `Even (m*n)` only to equate `(mn+1)/2` and `mn/2`; with exactly 2 dark and 2 light holes
   the counts match. No hidden use of `m, n ≥ 2` beyond membership.

## Prose nits in the docstring of `dominoes` (not mathematics)

- The headings are "1." and "2." but the explanations are labelled "Why 2?" then "Why 1?"; say "Why four fails" and
  "Why three suffices" (or keep numbers in order).
- "Why 2?" says "Take away two more squares of the colour of the corner": the corner is dark, and both extra squares
  (1,1) and (0,2) / (2,0) are dark. Say so once, a reader cannot see which colour it is.
- "Except 2 by 2": on 2 by 2, four missing squares leaves the empty board, which is covered, so the exception is needed;
  worth one clause.
- Part 2 does not claim anything for odd area; the text says "even number of squares", good.

Not checked: pages under `site/`, the 65 bases themselves (my own proof, `work/4261-gomo`).
