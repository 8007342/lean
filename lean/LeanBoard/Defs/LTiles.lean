import Mathlib.Data.Finset.Prod

/-!
# Definitions: boards covered by L-shaped tiles

A square of the board is a pair `(r, c)`: row `r` and column `c`, both counted from 0.
-/

namespace LTiles

/-- The four squares of a 2 by 2 block. `(r, c)` is the one with the smallest row and column. -/
def block (r c : ℕ) : Finset (ℕ × ℕ) := {(r, c), (r, c + 1), (r + 1, c), (r + 1, c + 1)}

/-- An **L-shaped tile**: a 2 by 2 block without one of its four squares. So it has three squares, and it may be turned
in any of the four ways. -/
def IsL (t : Finset (ℕ × ℕ)) : Prop := ∃ r c, ∃ s ∈ block r c, t = (block r c).erase s

/-- The tiles in the set `T` **cover** the board with `m` rows and `n` columns without the square `hole`:

* every tile is L-shaped;
* every square of every tile is on the board, and it is not the missing square;
* every other square of the board is in exactly one tile. So tiles do not overlap, and nothing is left open. -/
def Covers (m n : ℕ) (hole : ℕ × ℕ) (T : Finset (Finset (ℕ × ℕ))) : Prop :=
  (∀ t ∈ T, IsL t) ∧
  (∀ t ∈ T, ∀ s ∈ t, s.1 < m ∧ s.2 < n ∧ s ≠ hole) ∧
  ∀ r < m, ∀ c < n, (r, c) ≠ hole → ∃! t, t ∈ T ∧ (r, c) ∈ t

/-- Whichever single square of the `m` by `n` board is taken away, the rest can be covered. -/
def AlwaysCovered (m n : ℕ) : Prop := ∀ r < m, ∀ c < n, ∃ T, Covers m n (r, c) T

end LTiles
