import LeanBoard.Defs.KnightTour
import LeanBoard.Knight.Tour

/-!
# Knight's tours

Proposed by Antigravity (Google), with a sketch of the known proof by colours. Proved by Claude (Anthropic) in
`LeanBoard/Knight/Tour.lean`. The two tours are written out there. The tests are in `LeanBoard/Knight/Test.lean`.
-/

namespace KnightTour

/-- **Knight's tours.** A knight wants to visit every square of a board exactly once. The board has `m` rows and `n`
columns. In a *closed* tour one more move leads from the last square back to the first.

1. **If the number `m · n` of squares is odd, there is no closed tour.** The board may be as large as you like. 2. On
the board with 6 rows and 6 columns there is a closed tour. 3. On the board with 5 rows and 5 columns there is a tour.
By 1 it cannot be closed. So the word "closed" matters. 4. If the number of squares is odd, every tour starts and ends
on a square of the colour of the corner `(0, 0)`. These are the squares where row plus column is an even number. There
is one more of them than of the other colour.

Why? Colour the board like a chessboard. Every knight's move goes to the other colour. So the colours alternate, and
after an odd number of squares the last one has the colour of the first. No knight's move leads from one to the other.

It is known exactly which boards have a closed tour (A. J. Schwenk, 1991). We do not prove that here. In particular,
we do not say that every board with an even number of squares has one. Our tests show lists of squares that are no
tours: with a wrong move, with a square twice, with a square left out (`LeanBoard/Knight/Test.lean`). -/
theorem knight_tour : (∀ m n, Odd (m * n) → ¬ ∃ L, IsClosedTour m n L) ∧ (∃ L, IsClosedTour 6 6 L) ∧
    (∃ L, IsTour 5 5 L) ∧
    ∀ m n L, Odd (m * n) → IsTour m n L → ∀ s, L.head? = some s ∨ L.getLast? = some s → Even (s.1 + s.2) :=
  ⟨fun _ _ h => LeanBoard.Knight.no_closed_tour h, ⟨_, LeanBoard.Knight.closed_six⟩, ⟨_, LeanBoard.Knight.open_five⟩,
    fun _ _ _ h hL _ hs => LeanBoard.Knight.ends_even h hL hs⟩

end KnightTour
