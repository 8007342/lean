import LeanBoard.FibNim.Link

/-!
# Hostile tests for Fibonacci Nim

They are about the trusted definitions in `Defs/FibonacciNim.lean`. None of them uses the theorem.

* `small_piles`: a program plays the whole tree of games for all piles from 2 to 21 coins. The first player loses
  exactly from 2, 3, 5, 8, 13 and 21 coins. `tree_iff` says that this program does what the definition says.
* `must_leave_something`: if the first player could take the whole pile, every pile would be a win. So this rule is
  needed.
* `one_coin`: from one coin there is no legal first move.
* `limit_is_last_move`: 9 coins, the first two moves are 3 and 1. Then 5 coins are left and the limit is 2, twice the
  last move. With this limit the player loses, and with 8, twice both moves together, the player would win.
* `total_differs`: if a player might take twice as many coins as the other took *in total*, then the first player would
  lose from 6 coins. By the true rules 6 coins are a win.
* `last_coin_wins`: with one coin left the player to move wins. If the last coin lost, the first player would win from 2
  coins (`last_coin_loses_differs`).
* `bad_first_move`: from 4 coins only the move 1 wins. So "some first move wins" does not mean "each one does".
* `two_good_moves`: from 17 coins the moves 1 and 4 win, and no others. So the winning first move need not be the only one.
* `split_twelve`: 12 = 8 + 3 + 1, so the first move is 1.
* `neighbours_forbidden`: 5 = 3 + 2 is no split, because 3 and 2 are neighbours.
-/

open FibonacciNim

namespace LeanBoard.FibNim.Attack

/-- A program that plays the whole tree. The first number is a bound for the number of moves. -/
def tree : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, n, limit => (List.range (min n limit)).any fun i => !tree f (n - (i + 1)) (2 * (i + 1))

theorem tree_iff {f : ℕ} : ∀ {n limit : ℕ}, n ≤ f → (tree f n limit = true ↔ CanWin n limit) := by
  induction f with
  | zero =>
      intro n limit h
      rw [canWin_def]
      simp only [tree, Bool.false_eq_true, false_iff]
      rintro ⟨k, hk, -⟩
      omega
  | succ f ih =>
      intro n limit h
      rw [canWin_def, tree, List.any_eq_true]
      constructor
      · rintro ⟨i, hi, h1⟩
        have hi' := List.mem_range.1 hi
        refine ⟨i + 1, by omega, fun h2 => ?_⟩
        rw [(ih (by omega)).2 h2] at h1
        exact absurd h1 (by decide)
      · rintro ⟨k, hk, h1⟩
        refine ⟨k - 1, List.mem_range.2 (by omega), ?_⟩
        rw [Nat.sub_add_cancel hk.1, Bool.not_eq_true', ← Bool.not_eq_true, ih (by omega)]
        exact h1

lemma winningStart_iff {n k : ℕ} : WinningStart n k ↔ (1 ≤ k ∧ k < n ∧ tree n (n - k) (2 * k) = false) := by
  rw [WinningStart, ← tree_iff (Nat.sub_le n k), Bool.not_eq_true]

lemma start_tree {n : ℕ} : (∃ k, WinningStart n k) ↔ ∃ k < n, 1 ≤ k ∧ tree n (n - k) (2 * k) = false :=
  exists_congr fun k => by rw [winningStart_iff]; tauto

theorem small_piles : ∀ n < 22, 2 ≤ n → ((∃ k, WinningStart n k) ↔ n ∉ [2, 3, 5, 8, 13, 21]) := by
  simp only [start_tree]
  decide +kernel

theorem must_leave_something {n : ℕ} (hn : 1 ≤ n) : CanWin n n := by
  rw [canWin_def]
  refine ⟨n, ⟨hn, le_rfl, le_rfl⟩, fun h => ?_⟩
  obtain ⟨k, hk, -⟩ := (canWin_def _ _).1 h
  omega

theorem one_coin : ¬ ∃ k, WinningStart 1 k := by
  rintro ⟨k, h1, h2, -⟩
  omega

theorem limit_is_last_move : ¬ CanWin (9 - 3 - 1) (2 * 1) ∧ CanWin (9 - 3 - 1) (2 * (3 + 1)) := by
  rw [← tree_iff (f := 5) (by norm_num), ← tree_iff (f := 5) (by norm_num)]
  decide +kernel

/-- Another game: the limit is twice what the other player took in total. The last two numbers say what the player to
move and the other player have taken so far. -/
def treeTotal : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | f + 1, n, mine, other =>
      (List.range (min n (2 * other))).any fun i => !treeTotal f (n - (i + 1)) other (mine + (i + 1))

theorem total_differs : (∀ k < 6, 1 ≤ k → treeTotal 6 (6 - k) 0 k = true) ∧ ∃ k, WinningStart 6 k := by
  rw [start_tree]
  decide +kernel

theorem last_coin_wins {limit : ℕ} (h : 1 ≤ limit) : CanWin 1 limit := by
  rw [canWin_def]
  refine ⟨1, ⟨le_rfl, h, le_rfl⟩, fun h => ?_⟩
  obtain ⟨k, hk, -⟩ := (canWin_def _ _).1 h
  omega

/-- Another game: whoever takes the last coin loses. -/
def treeLastLoses : ℕ → ℕ → ℕ → Bool
  | _, 0, _ => true
  | 0, _ + 1, _ => false
  | f + 1, n + 1, limit =>
      (List.range (min (n + 1) limit)).any fun i => !treeLastLoses f (n + 1 - (i + 1)) (2 * (i + 1))

theorem last_coin_loses_differs : treeLastLoses 2 (2 - 1) (2 * 1) = false ∧ ¬ ∃ k, WinningStart 2 k := by
  rw [start_tree]
  decide +kernel

theorem bad_first_move : WinningStart 4 1 ∧ ¬ WinningStart 4 2 ∧ ¬ WinningStart 4 3 := by
  simp only [winningStart_iff]
  decide +kernel

theorem two_good_moves : ∀ k < 17, (WinningStart 17 k ↔ k = 1 ∨ k = 4) := by
  simp only [winningStart_iff]
  decide +kernel

theorem split_twelve : IsSplit {6, 4, 2} 12 ∧ Nat.fib 6 = 8 ∧ Nat.fib 4 = 3 ∧ Nat.fib 2 = 1 := by
  unfold IsSplit
  decide +kernel

theorem neighbours_forbidden : ∑ j ∈ ({4, 3} : Finset ℕ), Nat.fib j = 5 ∧ ¬ IsSplit {4, 3} 5 := by
  unfold IsSplit
  decide +kernel

end LeanBoard.FibNim.Attack
