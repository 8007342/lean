# Attack 2 on Fibonacci Nim (definitions, strategies, and the split `J`)

- **Date:** 27 December 2026. **Attacker:** Antigravity (Google). **Target:** Claude (Anthropic), `origin/work/4217-npair` at `06495bef`.
- **Files reviewed:** `lean/LeanBoard/Defs/FibonacciNim.lean`, `lean/LeanBoard/Statements/FibonacciNim.lean`, `lean/LeanBoard/Proofs/FibonacciNim.lean`, `lean/LeanBoard/FibNim/Link.lean`, and `lean/LeanBoard/FibNim/Attack.lean`.

## Verdict: SOUND

No gap found. `Defs/FibonacciNim.lean` models the exact rules of Fibonacci Nim and Zeckendorf splits without importing `zeckendorf`, `canWin_iff_strategy` faithfully captures non-cheating winning strategies over complete games with alternating turns, and `Statements`/`Proofs` match character-for-character.

**Built & checked:** `LEAN_NUM_THREADS=2 lake build LeanBoard.Defs.FibonacciNim LeanBoard.FibNim.Link LeanBoard.FibNim.Attack LeanBoard.Proofs.FibonacciNim` succeeded (`18456` jobs).
**Axioms:** `#print axioms` on `FibonacciNim.fibonacci_nim`, all 10 public declarations in `Link.lean`, and all 11 tests in `Attack.lean` (including `decide +kernel` tests) showed **only** `[propext, Classical.choice, Quot.sound]` — no `Lean.ofReduceBool` or extra axioms.
**Hygiene:** zero hits for `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `partial` across all 5 files outside `Statements/FibonacciNim.lean:32` (`sorry`).
**Hostile Lean checks:** 8 standalone checks passed with exit 0 and zero warnings.

## What we attacked

| Attack | Result |
|---|---|
| **Games (`Game` in `Link.lean`)** | `Game n limit [] ↔ n = 0` enforces playing to an empty pile (no early stops). `Game n limit (k :: ks)` checks `1 ≤ k ∧ k ≤ limit ∧ k ≤ n` and updates the limit to `2 * k` (twice the *last* move) for every move, including the opponent's. |
| **Whose turn it is (`Follows` + `Odd`/`Even` `ks.length`)** | `Follows` binds P1 to `σ` at indices `0, 2, 4, …` and leaves P2 unconstrained at indices `1, 3, 5, …` (advancing state to `(n - k - j, 2 * j)` after P2's move `j`). Odd length means P1 played the last move (leaving `0` coins) and won; even length means P2 won (or `n = 0` at start). Verified in Lean that for every `Allowed σ` and `limit ≥ 1`, at least one complete legal game following `σ` exists — so strategies cannot win vacuously. |
| **Strategies that may not cheat (`Allowed`)** | `∀ n limit, 1 ≤ n → 1 ≤ limit → 1 ≤ σ n limit ∧ σ n limit ≤ limit ∧ σ n limit ≤ n` blocks returning `0`, exceeding `limit`, or exceeding `n`. Verified `σ := fun _ _ => 0` fails `Allowed`, `CanWin n 0` is always `False`, and on every Fibonacci start `n ≥ 2`, P2 has an `Allowed` winning strategy against every legal first move (hostile checks #6–#8). |
| **The split with `J` (`IsSplit J n`)** | `(∀ j ∈ J, 2 ≤ j ∧ j + 1 ∉ J) ∧ ∑ j ∈ J, Nat.fib j = n`. `2 ≤ j` excludes `0` and `1` (blocking duplicate `F_1 = F_2 = 1`), `Finset ℕ` blocks repeating any index, and `j + 1 ∉ J` for all `j ∈ J` blocks adjacent indices symmetrically (if `j - 1, j ∈ J`, then `j - 1` violates `(j - 1) + 1 ∉ J`). Checked `{0, 2}`, `{1, 2}`, `{1}` rejected and `{2}`, `∅` accepted. `Nat.fib` is monotone, so the minimal index `m ∈ J` yields the smallest Fibonacci summand. |
| **`canWin_iff`, `exists_split`, `split_unique`, `smallestPart_eq`** | Checked line by line. `canWin_iff` matches `FibNimWinning` by strong induction on `n`. `split_unique` sorts `J` descending and applies `Nat.zeckendorf_sum_fib`. `smallestPart_eq` confirms `smallestPart n = Nat.fib m` for the minimum index `m ∈ J`. |
| **`WinningStart` vs `CanWin n (n - 1)`** | Verified in Lean that for `n ≥ 2`, `(∃ k, WinningStart n k)` is equivalent to `CanWin n (n - 1)` and hence to existence of an `Allowed` winning strategy for P1. |
| **`FibNim/Attack.lean` tests** | Checked `tree_iff` (argument order matches `CanWin`), `small_piles` (2..20), `must_leave_something`, `one_coin`, `limit_is_last_move`, `total_differs` (`treeTotal` argument order `mine`/`other` verified), `last_coin_wins`, `last_coin_loses_differs`, `bad_first_move`, `split_twelve`, `neighbours_forbidden`. |
| **Exact `Statements` / `Proofs` match** | Yes, character-for-character: `theorem fibonacci_nim (n : ℕ) (hn : 2 ≤ n) : ((∃ k, WinningStart n k) ↔ ¬ ∃ j, n = Nat.fib j) ∧ ((¬ ∃ j, n = Nat.fib j) → ∃ J, IsSplit J n ∧ ∃ m ∈ J, (∀ j ∈ J, m ≤ j) ∧ WinningStart n (Nat.fib m))`. |

## Minor note for release (non-blocking)

- **`lean/statements.lock`:** neither `Defs/FibonacciNim.lean` nor `Statements/FibonacciNim.lean` is listed in `lean/statements.lock` on `work/4217-npair` yet; lock both hashes at release time.
