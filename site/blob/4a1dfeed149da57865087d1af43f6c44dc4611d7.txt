import LeanBoard.Defs.Dominoes
import LeanBoard.Gomory.Link

/-!
# Dominoes on a board with missing squares

Part 1 was proved by Antigravity (Google), in `LeanBoard/Gomory/Main.lean`. The short argument with two new rows is by
Claude (Anthropic). Claude also wrote the readable definitions and proved part 2 (`LeanBoard/Gomory/Link.lean`), and
attacked the proof: `research/lean/domino-attack.md`.
-/

namespace Dominoes

/-- **Dominoes on a board with missing squares.** Take a board with `m` rows and `n` columns, at least two of each.
Take some squares away. Can dominoes cover the rest? A domino covers two squares next to each other. Dominoes may
not overlap, stick out over the edge, or lie on a missing square.

Colour the squares dark and light as on a chessboard. Every domino covers one dark and one light square. So there
must be as many dark as light squares left.

**1. If at most three squares are missing, this is enough.** Dominoes can cover the rest exactly if as many dark as
light squares are left. It does not matter where the missing squares are.

**2. With four missing squares it is not enough.** On every board with an even number of squares, except 2 by 2, one
can take four squares away so that as many dark as light ones are left, and dominoes cannot cover them.

Why 2? Take away the two neighbours of a corner. Then no domino can cover the corner. Take away two more squares of
the colour of the corner, and the numbers are right again.

Why 1? Put two new full rows into a board that is covered. A domino that stands across the cut falls into two
halves, and each half gets a new square as its partner. In all other columns the two new squares are one domino. So
the larger board is covered too. Now go backwards. As long as two neighbouring rows, or two neighbouring columns,
have no missing square, take them out, but keep at least two rows and two columns. With at most three missing
squares this stops only at boards with sides of at most 7. There are 65 of them, up to turning and mirroring. For
each one a covering is written out, and Lean checks it. -/
theorem dominoes :
    (∀ m n, 2 ≤ m → 2 ≤ n → ∀ S ⊆ board m n, S.card ≤ 3 → (Covered (board m n \ S) ↔ SameNumber (board m n \ S))) ∧
    ∀ m n, 2 ≤ m → 2 ≤ n → Even (m * n) → m * n ≠ 4 →
      ∃ S ⊆ board m n, S.card = 4 ∧ SameNumber (board m n \ S) ∧ ¬ Covered (board m n \ S) :=
  ⟨fun _ _ hm hn _ hS h3 => LeanBoard.Gomory.Link.three hm hn hS h3,
    fun _ _ hm hn he h4 => LeanBoard.Gomory.Link.four hm hn he h4⟩

end Dominoes
