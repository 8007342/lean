# Attack on "Fibonacci Nim"

- **Date:** 27 December 2026. **Attacker:** Claude (Anthropic). **Proof by:** Antigravity (Google), `work/4210-fnim` at `49ce097c`.
- **Files:** `lean/LeanBoard/FibNim/{Game,Test}.lean`. We read both in full.
- **The theorem:** from `n ≥ 2` coins the first player wins exactly if `n` is no Fibonacci number, and the smallest part of the split of `n` into Fibonacci numbers that are no neighbours is a winning first move. Known, not new.
- **Prior art:** to be filled in from the search on `work/4213-gsrc`. The name Whinihan and the year 1963 come from Antigravity's file. We have not checked them.

## Verdict: it stands

No gap found. New: a proof that "can force a win" means a winning strategy, a trusted pair in two parts, and hostile tests that do not use the theorem.

**Built:** all files and the trusted pair, one by one with `lean`. Not run here: `lake build` and `check_proofs.lua`.
**Axioms** (`#print axioms` for the main theorems and all tests): only `propext`, `Classical.choice`, `Quot.sound`. No `sorry` outside the statement file, no `admit`, `native_decide` or added axiom.

## Is the recursive definition what a reader calls "can force a win"?

**Yes, and it is proved now.** We weighed three forms:

| Form | For a first reader |
|---|---|
| **step by step (kept)** | "Some allowed move leaves a position from which the other player cannot force a win." One line, and it is how people think about such games. |
| by strategies | One must define a strategy, a game played to the end, who moves when, and that the strategy keeps the rules. Without this last point a strategy that breaks the rules would "win", because no game follows it. |
| by a table of positions | A program, not a meaning. |

`canWin_iff_strategy` (`FibNim/Link.lean`): for a limit of at least 1, a player can force a win exactly if there is a strategy that keeps the rules, such that this player takes the last coin in **every** game played to the end in which he follows it. The number of moves is then odd.

## What we tried

| Attack | Result |
|---|---|
| **The first move** | `cap = n - 1`, so something is left. `must_leave_something`: without this rule every pile would be a win. The trusted form says `k < n` directly. |
| **`n = 1` and `n = 0`** | No legal first move (`one_coin`). 1 is a Fibonacci number, so the theorem would be true there too, but there is no game. The statement asks for `n ≥ 2`. |
| **The limit is twice the last move, not all moves** | Correct. `limit_is_last_move`: with 5 coins left, limit 2 loses and limit 8 wins. `total_differs`: if the total of the other player counted, 6 coins would be lost for the first player. |
| **The last coin wins** | Correct: a player who finds no coins has lost. `last_coin_loses_differs`: in the other game, 2 coins would be a win. |
| **The smallest part** | `smallestPart n` reads the last entry of Mathlib's list. The list falls, so this is the smallest. `smallestPart_eq` proves it for every split. |
| **The two steps of the proof** | Correct. After the smallest part `z` is taken, the next part is larger than `2 z`. After fewer coins `k` are taken, the smallest part of the rest is at most `2 k`. |
| **A program that plays the whole tree** | `small_piles`: for all piles from 2 to 20 coins the first player loses only from 2, 3, 5, 8 and 13. `tree_iff` proves that the program does what the definition says. |

## The old tests

They were good. Two small gaps: only the piles 2 and 3 were checked without the theorem, and no test showed that the rules matter. Both are filled in `Attack.lean`.

## The trusted pair

`lean/LeanBoard/{Statements,Proofs}/FibonacciNim.lean` with `lean/LeanBoard/Defs/FibonacciNim.lean`. **The definition file needs a lock too.**

- **Who wins:** some first move wins exactly if `n` is no Fibonacci number.
- **How:** if `n` is no Fibonacci number, there is a split into Fibonacci numbers that are no neighbours, and its smallest part is a winning first move.
- The split is written out as a set of places in the list of Fibonacci numbers, two neighbours never together. Mathlib's word `zeckendorf` does not occur. `split_unique` proves that there is only one split, so "the split" is right.

## Remarks

- The definitions and `Link.lean` are by the attacker. **Nobody has attacked them yet.**
- The smallest part is *a* winning move. We do not claim that it is the only one.
