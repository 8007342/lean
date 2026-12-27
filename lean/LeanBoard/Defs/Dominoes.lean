import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod

/-!
# Definitions: dominoes on a board with missing squares

A square is a pair `(r, c)`: row `r` and column `c`, both counted from 0.
-/

namespace Dominoes

/-- The board with `m` rows and `n` columns. -/
def board (m n : ℕ) : Finset (ℕ × ℕ) := Finset.range m ×ˢ Finset.range n

/-- A **domino** covers two squares next to each other, in a row or in a column. -/
def IsDomino (D : Finset (ℕ × ℕ)) : Prop :=
  ∃ r c, D = {(r, c), (r, c + 1)} ∨ D = {(r, c), (r + 1, c)}

/-- Dominoes can **cover** the squares `R`. There is a set `T` such that

* everything in `T` is a domino;
* no domino lies on a square outside `R`;
* every square of `R` is in exactly one domino. So there is no gap and no overlap. -/
def Covered (R : Finset (ℕ × ℕ)) : Prop :=
  ∃ T : Finset (Finset (ℕ × ℕ)), (∀ D ∈ T, IsDomino D) ∧ (∀ D ∈ T, D ⊆ R) ∧ ∀ x ∈ R, ∃! D, D ∈ T ∧ x ∈ D

/-- **As many dark as light squares.** The squares are coloured as on a chessboard: `(r, c)` is dark if `r + c` is even,
and light if it is odd. So the corner `(0, 0)` is dark. -/
def SameNumber (R : Finset (ℕ × ℕ)) : Prop :=
  (R.filter fun x => (x.1 + x.2) % 2 = 0).card = (R.filter fun x => (x.1 + x.2) % 2 = 1).card

end Dominoes
