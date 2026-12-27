import LeanBoard.Defs.LTiles

/-!
# Statement: a board without one square, covered by L-shaped tiles

Trusted: this file's hash is in `lean/statements.lock`. Proofs go in `LeanBoard/Proofs/`.
Known mathematics, not new. Stated for this project, with the definitions in `LeanBoard/Defs/LTiles.lean`.

Prior art (search of 27 December 2026, `research/lean/boards-prior-art.md`, section AC):

* Part 1 is the Deficient Rectangle Theorem of Ash and Golomb, "Tiling Deficient Rectangles with Trominoes",
  Mathematics Magazine 77 (2004). We have not opened this paper. The statement comes from M. Aanjaneya,
  arXiv cs/0606059, Theorem 2. The search found no proof in Lean for a missing square anywhere on boards with other
  sides than `2 ^ n`.
* Part 2 goes back to S. W. Golomb (1954). It was proved in the prover Isabelle in 2008 (T. Nipkow and L. Paulson,
  "Fun With Tilings", Archive of Formal Proofs), and in Lean on 15 December 2026 (`tamnd/math3-lean`, `n` from 1 on).
* For a missing corner, and sides of at least 2, there is a proof in Lean in `slef/TilingPolyomino`.
-/

namespace LTiles

/-- **A board without one square, covered by L-shaped tiles.** Take a board with `m` rows and `n` columns, and take one
square away. Can the rest be covered by L-shaped tiles of three squares? The tiles may be turned. They may not overlap,
stick out over the edge, or lie on the missing square.

**1. All boards.** Let `m` be the shorter side, and at least 2. The rest can be covered, *whichever* square is missing,
exactly if these three conditions hold:

* `m · n` leaves the remainder 1 when divided by 3;
* `m` is not 5;
* `m` is 2 only if `n` is 2 as well.

**2. Sides 1, 2, 4, 8, 16, …** If both sides are `2 ^ n`, the rest can always be covered. For `n = 0` the board has only
one square. When it is taken away, nothing is left, and no tile is needed.

Why these conditions? Every tile has three squares, so the number `m · n - 1` of squares to cover must be a multiple of
3. On a board with 5 rows, let the second square of the middle row be missing. The tile on the first square of that row
then cuts off a corner, and no tile fits there. On a board with 2 rows and more than 2 columns, let the third square of
a row be missing. Four squares lie to the left of it, and only one tile can reach over. So 4 or 2 squares are left there
for whole tiles, which is no multiple of 3.

On such a board with 5 or with 2 rows, other missing squares may still work: the 5 by 5 board without a corner can be
covered.

Why can all the others be covered? Cut off a strip of 3 or 6 columns that does not contain the missing square. It can be
covered by tiles alone. Go on in this way, also with the rows, until the board is 4 by 4, 7 by 7, 8 by 8 or 11 by 11.
For the sides 7 and 11 the tiles are written out, and Lean checks them. The sides 4 and 8 belong to part 2: cut the
board into four quarters, and lay one tile in the middle, so that every quarter misses one square. -/
theorem l_tiles :
    (∀ m n, 2 ≤ m → m ≤ n → (AlwaysCovered m n ↔ m * n % 3 = 1 ∧ m ≠ 5 ∧ (m = 2 → n = 2))) ∧
    ∀ n, AlwaysCovered (2 ^ n) (2 ^ n) := by
  sorry

end LTiles
