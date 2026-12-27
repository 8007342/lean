import LeanBoard.Defs.Kings

/-!
# Statement: kings of a league

Trusted: this file's hash is in `lean/statements.lock`. Proofs go in `LeanBoard/Proofs/`.
Stated for this project, with the definitions in `LeanBoard/Defs/Kings.lean`.

Known mathematics, not new. H. G. Landau, 1953: there is a king. D. L. Silverman (problem, 1961) and J. W. Moon
(solution, 1962): three kings. The word "king" comes from S. B. Maurer, 1980. We opened none of these papers. We know
them from J. W. Moon's book "Topics on Tournaments", 1968, and from later papers. The whole theorem was in Lean before
us: `PaperLib/Combinatorics/Digraph/Tournament.lean` in google-deepmind/formal-papers. See section 3 of
`research/lean/games-prior-art.md`.
-/

namespace Kings

/-- **Kings of a league.** In a league with finitely many teams, and at least one, every two teams have played once,
and nobody drew. A team is a *king* if for every other team it has beaten that team, or has beaten someone who has. So
a king can answer every other team: "I beat you, or I beat a team that beat you." Then:

1. **There is always a king.**
2. **A team with the most wins is a king.** If several teams share the most wins, each of them is one.
3. If a team has beaten all others (a champion), then it is the only king.
4. **If there is no champion, then there are at least three different kings.**

So a league never has exactly two kings. A king need not have the most wins. Our tests show both, and a league with
exactly three kings (`LeanBoard/Kings/Link.lean` and `Attack.lean`).

Why three? Take a king `x`. It is no champion, so some teams have beaten it. The one of them with the most wins against
the others of them is a king too: call it `y`. In the same way there is a king `z` among the teams that have beaten `y`.
And `z` is not `x`, because `x` has lost to `y`. -/
theorem kings {Team : Type} [Finite Team] [Nonempty Team] {beats : Team → Team → Prop} (h : IsLeague beats) :
    (∃ k, IsKing beats k) ∧
    (∀ k, (∀ t, wins beats t ≤ wins beats k) → IsKing beats k) ∧
    (∀ c, IsChampion beats c → ∀ k, IsKing beats k ↔ k = c) ∧
    ((¬ ∃ c, IsChampion beats c) →
      ∃ x y z, x ≠ y ∧ y ≠ z ∧ z ≠ x ∧ IsKing beats x ∧ IsKing beats y ∧ IsKing beats z) := by
  sorry

end Kings
