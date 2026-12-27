import Mathlib

/-!
# Definition: Fibonacci Nim

Trusted: this file's hash is in `lean/statements.lock`. Written for this project. Tests in
`LeanBoard/FibNim/Attack.lean`.

Two players take coins from one pile in turn, at least one coin each time. The first player may not take the whole pile.
After that, a player may take at most twice as many coins as the other player took just before. Whoever takes the last
coin wins.
-/

namespace FibonacciNim

/-- There are `n` coins left, and the player whose turn it is may take at most `limit` of them. This player can force
a win: there is a number `k` of coins to take, allowed by the rules, such that the other player, with `n - k` coins
and the limit `2 * k`, cannot force a win.

With no coins left the answer is no: the other player took the last coin and has won. The definition uses itself, but
each time with fewer coins, so it comes to an end. -/
def CanWin (n limit : ℕ) : Prop :=
  ∃ k, ∃ _ : 1 ≤ k ∧ k ≤ limit ∧ k ≤ n, ¬ CanWin (n - k) (2 * k)
termination_by n
decreasing_by omega

/-- To take `k` coins is a winning first move from a pile of `n` coins: it takes at least one coin, it leaves at least
one, and then the other player cannot force a win. -/
def WinningStart (n k : ℕ) : Prop :=
  1 ≤ k ∧ k < n ∧ ¬ CanWin (n - k) (2 * k)

/-- `n` is split into Fibonacci numbers that are no neighbours. `Nat.fib 2 = 1`, `Nat.fib 3 = 2`, `Nat.fib 4 = 3`,
`Nat.fib 5 = 5`, `Nat.fib 6 = 8` and so on. The set `J` says which of them we take: if one is in it, then the next one
is not. Their sum is `n`. (`Nat.fib 0 = 0` and `Nat.fib 1 = 1` are not used, so that 1 occurs only once.) -/
def IsSplit (J : Finset ℕ) (n : ℕ) : Prop :=
  (∀ j ∈ J, 2 ≤ j ∧ j + 1 ∉ J) ∧ ∑ j ∈ J, Nat.fib j = n

end FibonacciNim
