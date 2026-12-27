import LeanBoard.Defs.FibonacciNim

/-!
# Statement: Fibonacci Nim

Trusted: this file's hash is in `lean/statements.lock`. Proofs go in `LeanBoard/Proofs/`.
Known mathematics, not new. Stated for this project, with the definitions in `LeanBoard/Defs/FibonacciNim.lean`.

Proved in Lean before us, for every limit of the first move: `library/MathlibExt/GameTheory/FibonacciNim.lean` in
https://github.com/facebookresearch/atlas-lean, December 2026. More in `research/lean/games-prior-art.md`.
-/

namespace FibonacciNim

/-- **Fibonacci Nim** (M. J. Whinihan, 1963). Two players take coins from one pile in turn, at least one coin each time.
The first player may not take the whole pile. After that, a player may take at most twice as many coins as the other
player took just before. Whoever takes the last coin wins. Let the pile have `n ≥ 2` coins.

**Who wins?** The first player can force a win exactly if `n` is no Fibonacci number. The Fibonacci numbers are 1, 2, 3,
5, 8, 13, 21 and so on: each is the sum of the two before it. If `n` is one of them, the second player can force a win.

**How?** Split `n` into Fibonacci numbers that are no neighbours in this list, and take the smallest of them. An
example: 12 = 8 + 3 + 1, so take 1 coin. The second part of the theorem says: if `n` is no Fibonacci number, then
there is such a split, and its smallest part is a winning first move. There is only one such split (`split_unique` in
our tests). In Lean `J` is the set of the places in the list, and `m` is the smallest place in `J`.

"Can force a win" is defined step by step: a player can force a win if some allowed move leaves a position from which
the other player cannot. Our tests prove that this is the same as having a winning strategy (`canWin_iff_strategy` in
`LeanBoard/FibNim/Link.lean`). -/
theorem fibonacci_nim (n : ℕ) (hn : 2 ≤ n) : ((∃ k, WinningStart n k) ↔ ¬ ∃ j, n = Nat.fib j) ∧
    ((¬ ∃ j, n = Nat.fib j) →
      ∃ J, IsSplit J n ∧ ∃ m ∈ J, (∀ j ∈ J, m ≤ j) ∧ WinningStart n (Nat.fib m)) := by
  sorry

end FibonacciNim
