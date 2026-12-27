import Mathlib

/-!
# Definition: a knight's tour

Trusted: this file's hash is in `lean/statements.lock`. Written for this project. Tests in `LeanBoard/Knight/Test.lean`.

A board has `m` rows and `n` columns. A square is a pair `(r, c)`: its row `r` and its column `c`. Both are counted from
0, so the squares of the board are those with `r < m` and `c < n`.
-/

namespace KnightTour

/-- A knight can go from the square `s` to the square `t`: one step in one direction and two in the other. (The bars
mean the size of the difference, without its sign.) -/
def KnightMove (s t : ℕ × ℕ) : Prop :=
  (|(s.1 : ℤ) - t.1| = 1 ∧ |(s.2 : ℤ) - t.2| = 2) ∨ (|(s.1 : ℤ) - t.1| = 2 ∧ |(s.2 : ℤ) - t.2| = 1)

/-- The list `L` of squares is a knight's tour of the board with `m` rows and `n` columns:
* all squares in the list are on the board;
* every square of the board is in the list exactly once (`count` says how often);
* from each square in the list to the next one there is a knight's move (`IsChain`).

The tour may end anywhere. So this is what is often called an *open* tour. -/
def IsTour (m n : ℕ) (L : List (ℕ × ℕ)) : Prop :=
  (∀ s ∈ L, s.1 < m ∧ s.2 < n) ∧ (∀ r < m, ∀ c < n, L.count (r, c) = 1) ∧ L.IsChain KnightMove

/-- The tour is *closed*: there is a first and a last square in the list, and one more knight's move leads from the last
one back to the first. So on a board with one square there is a tour, but no closed one: a knight cannot move from a
square to itself. An empty board has no closed tour either. -/
def IsClosedTour (m n : ℕ) (L : List (ℕ × ℕ)) : Prop :=
  IsTour m n L ∧ ∃ first last, L.head? = some first ∧ L.getLast? = some last ∧ KnightMove last first

end KnightTour
