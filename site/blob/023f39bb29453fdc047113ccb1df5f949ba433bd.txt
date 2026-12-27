import Mathlib

/-!
# Definition: tiling a board with bars

Trusted: this file's hash is in `lean/statements.lock`. Written for this project. Tests in `LeanBoard/Bars/Attack.lean`.

A square of the board is a pair `(r, c)`: its row `r` and its column `c`. Both are counted from 0. So the board with `a`
rows and `b` columns has the squares with `r < a` and `c < b`.
-/

namespace BarTiling

/-- `B` is a bar of `k` squares in a line. It lies flat, in one row `r` and in the columns `c, c + 1, …, c + k - 1`.
Or it stands upright, in one column `c` and in the rows `r, r + 1, …, r + k - 1`. -/
def IsBar (k : ℕ) (B : Set (ℕ × ℕ)) : Prop :=
  ∃ r c, B = {p | p.1 = r ∧ c ≤ p.2 ∧ p.2 < c + k} ∨ B = {p | p.2 = c ∧ r ≤ p.1 ∧ p.1 < r + k}

/-- The board with `a` rows and `b` columns can be tiled with bars of `k` squares. There is a collection `T` such that
* everything in `T` is a bar of `k` squares;
* no bar sticks out of the board;
* every square of the board is in exactly one bar (`∃!` means "there is exactly one"). So there is no gap and no
  overlap.
-/
def CanTile (a b k : ℕ) : Prop :=
  ∃ T : Set (Set (ℕ × ℕ)), (∀ B ∈ T, IsBar k B) ∧ (∀ B ∈ T, ∀ p ∈ B, p.1 < a ∧ p.2 < b) ∧
    ∀ r < a, ∀ c < b, ∃! B, B ∈ T ∧ (r, c) ∈ B

end BarTiling
