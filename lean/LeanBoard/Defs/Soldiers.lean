import Mathlib

/-!
# Definition: the game of Conway's soldiers

Trusted: this file's hash is in `lean/statements.lock`. Written for this project. Tests in
`LeanBoard/Soldiers/Test.lean`.

The board is a sheet of graph paper without end. A square is a pair `(x, y)` of whole numbers: `x` says how far to the
right it is, and `y` is its row. Rows with larger numbers are higher up. An army is a finite set of squares: those
with a peg on them. So there is at most one peg on a square.
-/

namespace Soldiers

/-- One move leads from the army `A` to the army `B`. A peg on the square `(x, y)` jumps over its neighbour. The step
`(dx, dy)` to this neighbour goes right, left, up or down.
* There is a peg on `(x, y)`, and there is one on the neighbour square `(x + dx, y + dy)`.
* The next square in the same direction is empty.
* The peg lands there, and the peg that it jumped over is taken away. `erase` takes a square out of the set, and
  `insert` puts one in.
-/
def Jump (A B : Finset (ℤ × ℤ)) : Prop :=
  ∃ x y dx dy : ℤ, ((dx, dy) = (1, 0) ∨ (dx, dy) = (-1, 0) ∨ (dx, dy) = (0, 1) ∨ (dx, dy) = (0, -1)) ∧
    (x, y) ∈ A ∧ (x + dx, y + dy) ∈ A ∧ (x + 2 * dx, y + 2 * dy) ∉ A ∧
    B = insert (x + 2 * dx, y + 2 * dy) ((A.erase (x, y)).erase (x + dx, y + dy))

/-- Some army of `m` pegs, all of them on row 0 or below at the start, can bring a peg to row `n` by finitely many
moves. (`Relation.ReflTransGen Jump A B` says that finitely many moves, or none, lead from `A` to `B`.) -/
def CanReach (m : ℕ) (n : ℤ) : Prop :=
  ∃ A B : Finset (ℤ × ℤ), A.card = m ∧ (∀ p ∈ A, p.2 ≤ 0) ∧ Relation.ReflTransGen Jump A B ∧ ∃ p ∈ B, p.2 = n

end Soldiers
