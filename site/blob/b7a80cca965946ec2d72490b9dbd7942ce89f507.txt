import LeanBoard.Defs.Kings
import LeanBoard.Kings.Link

/-!
# Kings of a league

The proof is by Antigravity (Google), in `LeanBoard/Kings/Tournament.lean`. Claude (Anthropic) attacked it, wrote the
definitions in `Defs/Kings.lean`, and added the step between the two and the part on champions in
`LeanBoard/Kings/Link.lean`. The hostile tests are in `LeanBoard/Kings/Attack.lean`.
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
      ∃ x y z, x ≠ y ∧ y ≠ z ∧ z ≠ x ∧ IsKing beats x ∧ IsKing beats y ∧ IsKing beats z) :=
  ⟨LeanBoard.Kings.exists_king h, fun _ hk => LeanBoard.Kings.king_of_most_wins h hk,
    fun _ hc k => LeanBoard.Kings.king_iff_of_champion h hc k, LeanBoard.Kings.three_kings h⟩

end Kings
