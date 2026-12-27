import LeanBoard.Defs.KnightTour
import LeanBoard.Knight.All

/-!
# Knight's tours

Proposed by Antigravity (Google), with a sketch of the known proof by colours. Proved by Claude (Anthropic):

* the colours, and where a tour ends: `LeanBoard/Knight/Tour.lean`;
* gluing two tours: `LeanBoard/Knight/Glue.lean`;
* both sides at least 5: `LeanBoard/Knight/Large.lean`;
* the boards without a closed tour: `LeanBoard/Knight/Cycle.lean`;
* 3 rows, and the whole answer: `LeanBoard/Knight/All.lean`. There, `closed_swap` says that rows and columns may be
  exchanged.

The tests are in `LeanBoard/Knight/Test.lean`: lists of squares that are no tours.
-/

namespace KnightTour

/-- **Which boards have a knight's tour?** A knight wants to visit every square of a board exactly once. The board has
`m` rows and `n` columns. In a *closed* tour one more move leads from the last square back to the first.

**1. Closed tours.** Let `m` be the shorter side, so `1 ≤ m ≤ n`. There is a closed tour, except in these cases:

* the number `m · n` of squares is odd;
* the shorter side is 1, 2 or 4;
* the board is 3 by 4, 3 by 6 or 3 by 8.

In each of these cases there is no closed tour.

**2. Open tours.** If both sides are at least 5, there is a tour. If the number of squares is odd, it cannot be closed.
We do not say which smaller boards have a tour that is not closed.

**3. Where a tour ends.** If the number of squares is odd, every tour starts and ends on a square of the colour of the
corner `(0, 0)`. These are the squares where row plus column is an even number.

Why are there exceptions? Colour the board like a chessboard. Every knight's move goes to the other colour. So a closed
tour has as many squares of one colour as of the other, and their number is even. With 1 row there is no move at all, and
with 2 rows there is only one move from a corner. With 4 rows, a knight on an outer row can only go to an inner row.
There are as many outer squares as inner ones. So a closed tour would alternate between outer and inner rows, and also
between the two colours. Then all outer squares would have the same colour, which is false. On the three boards with 3
rows, some squares have only two moves, and this leaves the knight too little choice.

Why do all other boards have a closed tour? Some small ones are written out, and Lean checks every move. Larger ones are
glued together: take one move out of a tour, and lead the knight through a new piece of the board in between. -/
theorem knight_tour :
    (∀ m n, 1 ≤ m → m ≤ n → ((∃ L, IsClosedTour m n L) ↔
      ¬ (Odd (m * n) ∨ m = 1 ∨ m = 2 ∨ m = 4 ∨ (m = 3 ∧ (n = 4 ∨ n = 6 ∨ n = 8))))) ∧
    (∀ m n, 5 ≤ m → 5 ≤ n → ∃ L, IsTour m n L) ∧
    ∀ m n L, Odd (m * n) → IsTour m n L → ∀ s, L.head? = some s ∨ L.getLast? = some s → Even (s.1 + s.2) :=
  ⟨fun _ _ hm hmn => LeanBoard.Knight.closed_iff hm hmn, fun _ _ hm hn => (LeanBoard.Knight.closed_tour_iff hm hn).2,
    fun _ _ _ h hL _ hs => LeanBoard.Knight.ends_even h hL hs⟩

end KnightTour
