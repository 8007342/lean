import LeanBoard.Defs.PegSolitaire
import LeanBoard.Solitaire.Games

/-!
# Peg solitaire on the English and on the French board

Proposed by Antigravity (Google), with a sketch of the known proof by colours, for the middle hole. Proved by Claude
(Anthropic), who also added the parts about all other holes:

* what no jump can change: `LeanBoard/Solitaire/Invariant.lean`;
* the program that replays a game, and why it is right: `LeanBoard/Solitaire/Replay.lean`;
* the 31 games, and the exact answers: `LeanBoard/Solitaire/Games.lean`;
* tests: `LeanBoard/Solitaire/Test.lean`.
-/

namespace PegSolitaire

/-- **Peg solitaire.** Every hole of the board has a peg, except one. A peg may jump in a straight line over a peg
next to it, into an empty hole behind it. The peg that was jumped over is taken away. One would like to have a single
peg left at the end. In which hole can it stand?

**1. The English board, 33 holes, with the middle empty at the start.** The last peg can stand in the middle, or at the
end of one of the four arms, in the middle of the outer row. These five holes can all be reached, and no other hole can.

**2. The French board, 37 holes, with the middle empty at the start.** This is impossible: one can never end with a
single peg.

**3. The English board with any hole `s` empty at the start.** The last peg can stand in `q` exactly if the rows of
`s` and `q` differ by a multiple of 3 (0, 3 or 6), and the columns too. In particular it can always stand in the hole
that was empty at the start.

**4. The French board with any hole `s` empty at the start.** Count rows and columns from 0 to 6. One can end with a
single peg exactly if one of the two numbers of `s` is a multiple of 3 and the other is not. These are 16 of the 37
holes.

**5. Where the last peg can then stand on the French board.** Exactly in the holes `q` for which the two rows add up
to a multiple of 3, and the two columns too.

Why are the other holes impossible? Colour the holes along the diagonals with three colours, in turn. Three holes in a
line then have three different colours. So in each jump two colours lose one peg, and the third gains one: each of the
three numbers of pegs changes from even to odd or from odd to even. On the French board with the middle empty, each
colour has 12 pegs. So the three numbers are always all even or all odd. A single peg would mean 1, 0 and 0, which is
false. On the English board the numbers are 10, 11 and 11. So the last peg must have the first colour. The diagonals
in the other direction give the same again, and only five holes have the right colour both times.

Why are all others possible? A computer program searched for 31 games, one for each case up to turning and mirroring the
board. They are written out, and Lean checks every jump. -/
theorem peg_solitaire :
    (∀ q, CanEnd english (3, 3) q ↔ q ∈ ({(3, 3), (0, 3), (6, 3), (3, 0), (3, 6)} : Finset (ℕ × ℕ))) ∧
    (¬ ∃ q, CanEnd french (3, 3) q) ∧
    (∀ s ∈ english, ∀ q ∈ english, (CanEnd english s q ↔ s.1 % 3 = q.1 % 3 ∧ s.2 % 3 = q.2 % 3)) ∧
    (∀ s ∈ french, ((∃ q, CanEnd french s q) ↔ (3 ∣ s.1 ∧ ¬ 3 ∣ s.2) ∨ (¬ 3 ∣ s.1 ∧ 3 ∣ s.2))) ∧
    ∀ s ∈ french, ∀ q ∈ french, (3 ∣ s.1 ∧ ¬ 3 ∣ s.2) ∨ (¬ 3 ∣ s.1 ∧ 3 ∣ s.2) →
      (CanEnd french s q ↔ 3 ∣ s.1 + q.1 ∧ 3 ∣ s.2 + q.2) :=
  ⟨LeanBoard.Solitaire.english_middle, LeanBoard.Solitaire.french_middle,
    fun _ hs _ hq => LeanBoard.Solitaire.english_iff hs hq, fun _ hs => LeanBoard.Solitaire.french_start hs,
    fun _ hs _ hq h => (LeanBoard.Solitaire.french_iff hs hq).trans (and_iff_right h)⟩

end PegSolitaire
