import LeanBoard.FibNim.Game

/-!
# Tests for Fibonacci Nim

* `empty_pile_loses`, `one_coin_wins_without_restriction`: boundary checks for `n = 0` and `n = 1`.
* `losing_2_direct`, `losing_3_direct`: direct game-tree proofs (without `fibonacci_nim`) verifying
  that `FibNimWinning` matches the actual game rules.
* `losing_2`, `losing_3`, `losing_5`, `losing_8`: Fibonacci starts lose.
* `winning_4`, `winning_6`, `winning_7`, `winning_12`: non-Fibonacci starts win, with explicit
  winning first moves (`1, 1, 2, 1`).
* `bad_move_from_4`: from `n = 4`, taking `2` instead of `1` hands the opponent a win.
-/

namespace LeanBoard.FibNim.Test

theorem empty_pile_loses (cap : ℕ) : ¬ FibNimWinning 0 cap :=
  fibNimWinning_zero cap

theorem one_coin_wins_without_restriction : FibNimWinning 1 1 := by
  rw [fibNimWinning_iff_def]
  exact ⟨1, le_rfl, le_rfl, fibNimWinning_zero 2⟩

/-- Direct game-tree proof for `n = 2`: P1 must take `1`, leaving `(1, 2)` for P2 to finish. -/
theorem losing_2_direct : ¬ FibNimWinning 2 1 := by
  rw [fibNimWinning_iff_def]
  rintro ⟨k, hk1, hk2, hloss⟩
  have hk : k = 1 := by omega
  subst hk
  exact hloss (by
    rw [fibNimWinning_iff_def]
    exact ⟨1, le_rfl, by omega, fibNimWinning_zero 2⟩)

/-- Direct game-tree proof for `n = 3`: P1 takes `1` (P2 takes `2`) or `2` (P2 takes `1`). -/
theorem losing_3_direct : ¬ FibNimWinning 3 2 := by
  rw [fibNimWinning_iff_def]
  rintro ⟨k, hk1, hk2, hloss⟩
  have hcases : k = 1 ∨ k = 2 := by omega
  rcases hcases with rfl | rfl
  · exact hloss (by
      rw [fibNimWinning_iff_def]
      exact ⟨2, by omega, by omega, fibNimWinning_zero 4⟩)
  · exact hloss (by
      rw [fibNimWinning_iff_def]
      exact ⟨1, le_rfl, by omega, fibNimWinning_zero 2⟩)

theorem losing_2 : ¬ FibNimWinning 2 1 := by
  rw [fibonacci_nim (by norm_num)]
  push Not
  exact ⟨3, by decide⟩

theorem losing_3 : ¬ FibNimWinning 3 2 := by
  rw [fibonacci_nim (by norm_num)]
  push Not
  exact ⟨4, by decide⟩

theorem losing_5 : ¬ FibNimWinning 5 4 := by
  rw [fibonacci_nim (by norm_num)]
  push Not
  exact ⟨5, by decide⟩

theorem losing_8 : ¬ FibNimWinning 8 7 := by
  rw [fibonacci_nim (by norm_num)]
  push Not
  exact ⟨6, by decide⟩

theorem winning_4 : 1 = smallestPart 4 ∧ ¬ FibNimWinning (4 - 1) (2 * 1) ∧ FibNimWinning 4 3 := by
  have hsp : smallestPart 4 = 1 := by
    have hrep : ([4, 2] : List ℕ).IsZeckendorfRep := by simp [List.IsZeckendorfRep]
    have hsum : (([4, 2] : List ℕ).map Nat.fib).sum = 4 := by decide
    have hz : Nat.zeckendorf 4 = [4, 2] := hsum ▸ Nat.zeckendorf_sum_fib hrep
    rw [smallestPart, hz]
    decide
  refine ⟨hsp.symm, ?_, (fibNimWinning_iff (by norm_num)).2 (by omega)⟩
  rw [show (4 - 1 : ℕ) = 3 by norm_num, show (2 * 1 : ℕ) = 2 by norm_num]
  exact losing_3_direct

theorem winning_6 : 1 = smallestPart 6 ∧ ¬ FibNimWinning (6 - 1) (2 * 1) ∧ FibNimWinning 6 5 := by
  have hsp : smallestPart 6 = 1 := by
    have hrep : ([5, 2] : List ℕ).IsZeckendorfRep := by simp [List.IsZeckendorfRep]
    have hsum : (([5, 2] : List ℕ).map Nat.fib).sum = 6 := by decide
    have hz : Nat.zeckendorf 6 = [5, 2] := hsum ▸ Nat.zeckendorf_sum_fib hrep
    rw [smallestPart, hz]
    decide
  have hw := winning_move (n := 6) (cap := 5) (by norm_num) (by omega)
  exact ⟨hsp.symm, hsp ▸ hw.2.2, (fibNimWinning_iff (by norm_num)).2 (by omega)⟩

theorem winning_7 : 2 = smallestPart 7 ∧ ¬ FibNimWinning (7 - 2) (2 * 2) ∧ FibNimWinning 7 6 := by
  have hsp : smallestPart 7 = 2 := by
    have hrep : ([5, 3] : List ℕ).IsZeckendorfRep := by simp [List.IsZeckendorfRep]
    have hsum : (([5, 3] : List ℕ).map Nat.fib).sum = 7 := by decide
    have hz : Nat.zeckendorf 7 = [5, 3] := hsum ▸ Nat.zeckendorf_sum_fib hrep
    rw [smallestPart, hz]
    decide
  have hw := winning_move (n := 7) (cap := 6) (by norm_num) (by omega)
  exact ⟨hsp.symm, hsp ▸ hw.2.2, (fibNimWinning_iff (by norm_num)).2 (by omega)⟩

theorem winning_12 :
    1 = smallestPart 12 ∧ ¬ FibNimWinning (12 - 1) (2 * 1) ∧ FibNimWinning 12 11 := by
  have hsp : smallestPart 12 = 1 := by
    have hrep : ([6, 4, 2] : List ℕ).IsZeckendorfRep := by simp [List.IsZeckendorfRep]
    have hsum : (([6, 4, 2] : List ℕ).map Nat.fib).sum = 12 := by decide
    have hz : Nat.zeckendorf 12 = [6, 4, 2] := hsum ▸ Nat.zeckendorf_sum_fib hrep
    rw [smallestPart, hz]
    decide
  have hw := winning_move (n := 12) (cap := 11) (by norm_num) (by omega)
  exact ⟨hsp.symm, hsp ▸ hw.2.2, (fibNimWinning_iff (by norm_num)).2 (by omega)⟩

/-- From `n = 4`, taking `2` instead of `1` hands the opponent a winning position `(2, 4)`. -/
theorem bad_move_from_4 : FibNimWinning (4 - 2) (2 * 2) := by
  rw [fibNimWinning_iff_def]
  exact ⟨2, by omega, by omega, fibNimWinning_zero 4⟩

end LeanBoard.FibNim.Test
