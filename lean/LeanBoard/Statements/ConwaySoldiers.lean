import LeanBoard.Defs.Soldiers

/-!
# Statement: Conway's soldiers

Trusted: this file's hash is in `lean/statements.lock`. Proofs go in `LeanBoard/Proofs/`.
Known mathematics, not new. Stated for this project, with the definition in `LeanBoard/Defs/Soldiers.lean`.

The year 1961 is from Bell, Hirschberg and Guerrero-Garcia (2007), who cite a personal message of J. Beasley. Proved in
Isabelle before us, both halves, by V. Bürgin, 2022: https://github.com/Vuenc/Conways-Soldiers-Isabelle. We found no
Lean proof on 27 December 2026: `research/lean/games-prior-art.md`.
-/

namespace Soldiers

/-- **Conway's soldiers: row 4 yes, row 5 no** (J. H. Conway, 1961). Draw a line on a sheet of graph paper without
end. Put as many pegs as you like on squares below the line, at most one on each square, but only finitely many. A
move is a jump, as in peg solitaire: a peg jumps over a neighbour, up, down, left or right, onto the empty square
behind it, and the jumped peg is taken away. How far above the line can a peg come?

**Row 1 can be reached with 2 pegs, row 2 with 4, row 3 with 8 and row 4 with 20. No army, however large, ever brings a
peg to row 5 or higher.** (`CanReach m n` says that some army of `m` pegs can bring a peg to row `n`. The rows below the
line have the numbers 0, -1, -2, ….) We do not say here that fewer pegs are not enough for the rows 1 to 4. Armies with
infinitely many pegs are not covered.

Why not row 5? Give every square a weight. A chosen square on row 5 weighs 1, and with every step away from it the
weight is multiplied by `g = 0.618…`, that is 1 divided by the golden ratio. Because of `g + g² = 1`, no jump makes
the army heavier. And all squares below the line, infinitely many, together weigh exactly 1. So a finite army weighs
less than 1, and it can never pay for a peg on the chosen square. -/
theorem conway_soldiers : CanReach 2 1 ∧ CanReach 4 2 ∧ CanReach 8 3 ∧ CanReach 20 4 ∧
    ∀ m n, 5 ≤ n → ¬ CanReach m n := by
  sorry

end Soldiers
