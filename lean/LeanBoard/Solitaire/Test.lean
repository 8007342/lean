import LeanBoard.Solitaire.Games

/-!
# Tests for peg solitaire

* The boards have the right shape (`holes`, `rows`).
* Moves that are not allowed are refused (`refused`), and a game with one jump left out is refused (`one_left_out`).
* The rules matter. If a jump went diagonally, or if the peg in the middle stayed, then the signs would change
  (`diagonal_breaks`, `staying_breaks`).
* Every jump takes away exactly one peg (`one_less`). So a game has 31 jumps on the English board and 35 on the French
  one.
* The numbers of pegs of each colour in the explanation (`colours`).
* The first empty hole matters. On the French board 16 of the 37 holes work (`sixteen`). On the English board all work
  (`english_every`).
-/

open PegSolitaire

namespace LeanBoard.Solitaire.Test

theorem holes : english.card = 33 ∧ french.card = 37 := by decide +kernel

/-- The number of holes in each row. -/
theorem rows : (List.range 7).map (fun r => (english.filter fun h => h.1 = r).card) = [3, 3, 7, 7, 7, 3, 3] ∧
    (List.range 7).map (fun r => (french.filter fun h => h.1 = r).card) = [3, 5, 7, 7, 7, 5, 3] := by decide +kernel

/-- With the middle empty, the program refuses: a diagonal jump into the middle, a jump onto a peg, a jump over an empty
hole, a jump off the board, and a peg that moves to the next hole. It allows the jump from `(3, 1)` to the middle. -/
theorem refused : let m := (2 ^ 49 - 1) ^^^ 2 ^ num (3, 3)
    step english m 1133 = none ∧ step english m 0222 = none ∧ step english m 3234 = none ∧ step english m 2202 = none ∧
      step english m 2200 = none ∧ step english m 3233 = none ∧ (step english m 3133).isSome = true := by
  decide +kernel

/-- The first written game without its last jump does not end with one peg. -/
theorem one_left_out : ∀ g ∈ englishGames.take 1, check english g.1 g.2.1 g.2.2 = true ∧
    check english g.1 g.2.1 g.2.2.dropLast = false := by decide +kernel

/-- A diagonal is not a line, and for a jump along it the rule of the signs would be false. -/
theorem diagonal_breaks : ¬ InLine (0, 0) (1, 1) (2, 2) ∧
    mark 2 1 (0, 0) * mark 2 1 (1, 1) ≠ mark 2 1 (2, 2) := by decide

/-- If the peg in the middle stayed, the sign would change. -/
theorem staying_breaks : InLine (3, 1) (3, 2) (3, 3) ∧
    mark 1 0 (3, 1) * mark 1 0 (3, 2) ≠ mark 1 0 (3, 2) * mark 1 0 (3, 3) := by decide

/-- Every jump takes away exactly one peg. -/
theorem one_less {B P Q : Finset (ℕ × ℕ)} (h : Jump B P Q) : Q.card + 1 = P.card := by
  obtain ⟨a, b, c, hl, ha, hb, -, hc, rfl⟩ := h
  have hb' : b ∈ P.erase a := Finset.mem_erase.2 ⟨(InLine.ne hl).1.symm, hb⟩
  rw [Finset.card_insert_of_notMem fun h => hc (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)),
    Finset.card_erase_add_one hb', Finset.card_erase_add_one ha]

/-- The numbers of pegs with the colours 0, 1, 2 when the middle is empty, for both directions of the diagonals. -/
theorem colours : ∀ k ∈ [1, 2],
    (List.range 3).map (fun i => ((english.erase (3, 3)).filter fun h => (h.1 + k * h.2) % 3 = i).card) = [10, 11, 11] ∧
    (List.range 3).map (fun i => ((french.erase (3, 3)).filter fun h => (h.1 + k * h.2) % 3 = i).card) =
      [12, 12, 12] := by
  decide +kernel

/-- On the French board 16 holes can be the first empty one. -/
theorem sixteen : (french.filter fun s => (3 ∣ s.1 ∧ ¬ 3 ∣ s.2) ∨ (¬ 3 ∣ s.1 ∧ 3 ∣ s.2)).card = 16 := by decide +kernel

/-- On the English board every hole can be the first empty one, and the last peg can stand in the same hole. -/
theorem english_every {s : ℕ × ℕ} (hs : s ∈ english) : CanEnd english s s := (english_iff hs hs).2 ⟨rfl, rfl⟩

end LeanBoard.Solitaire.Test
