import LeanBoard.Defs.LTiles
import LeanBoard.Tromino.Link

/-!
# A board without one square, covered by L-shaped tiles

Proved by Antigravity (Google): part 2 in `LeanBoard/Tromino/Tiling.lean`, part 1 in
`LeanBoard/Tromino/Rectangles.lean`.
The readable definitions, and the link to those of the proof (`LeanBoard/Tromino/Link.lean`), are by Claude (Anthropic),
who also attacked the proof: `LeanBoard/Tromino/Attack.lean` and `research/lean/tromino-attack.md`.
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
    ∀ n, AlwaysCovered (2 ^ n) (2 ^ n) :=
  ⟨fun m n hm hmn => by
      rw [LeanBoard.Tromino.alwaysCovered_iff, LeanBoard.Tromino.ash_golomb_iff hm hmn, and_comm (a := m ≠ 5)],
    fun n => (LeanBoard.Tromino.alwaysCovered_iff _ _).2 fun _ hh => LeanBoard.Tromino.golomb_tromino n hh⟩

end LTiles
