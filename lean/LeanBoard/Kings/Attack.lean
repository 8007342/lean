import LeanBoard.Kings.Link

/-!
# Hostile tests for "kings of a league"

They are about the trusted definitions in `Defs/Kings.lean`.

* `three_exactly`: a league of four teams with exactly three kings. So "at least three" cannot be made better.
* `king_with_few_wins`: in the same league, team 3 is a king with one win, and team 0 has two wins. So a king need not
  have the most wins.
* `win_no_king`: in the same league, team 2 has one win as well, and it is no king. So the number of wins does not
  decide who is a king.
* `one_exactly`: a league of four teams with exactly one king, its champion.
* `two_teams`: with two teams there is one king. `LeanBoard.Kings.not_exactly_two` says that two kings alone never
  happen.
* `draw_breaks`: if two teams draw, there need not be a king. So "nobody drew" is needed.
* `no_teams`: without teams there is no king. So "at least one team" is needed.
* `infinite_breaks`: with infinitely many teams there need not be a king. So "finitely many teams" is needed.
-/

open Kings

namespace LeanBoard.Kings.Attack

/-- Team 0 beats 1 and 2, team 1 beats 2 and 3, team 2 beats 3, and team 3 beats 0. -/
def four (a b : Fin 4) : Prop :=
  (a, b) ∈ [((0 : Fin 4), (1 : Fin 4)), (0, 2), (1, 2), (1, 3), (2, 3), (3, 0)]

instance : DecidableRel four := fun _ _ => List.instDecidableMemOfLawfulBEq _ _

theorem four_league : IsLeague four := by
  unfold IsLeague
  decide

theorem three_exactly : ∀ k, _root_.Kings.IsKing four k ↔ k ≠ 2 := by
  unfold _root_.Kings.IsKing
  decide

theorem four_no_champion : ¬ ∃ c, IsChampion four c := by
  unfold IsChampion
  decide

theorem king_with_few_wins : _root_.Kings.IsKing four 3 ∧ wins four 3 = 1 ∧ wins four 0 = 2 := by
  refine ⟨(three_exactly 3).2 (by decide), ?_, ?_⟩ <;> rw [wins_eq] <;> decide

theorem win_no_king : ¬ _root_.Kings.IsKing four 2 ∧ wins four 2 = 1 := by
  refine ⟨fun h => (three_exactly 2).1 h rfl, ?_⟩
  rw [wins_eq]
  decide

/-- Team 0 beats all others, and 1 beats 2, 2 beats 3, 3 beats 1. -/
def champ (a b : Fin 4) : Prop :=
  (a, b) ∈ [((0 : Fin 4), (1 : Fin 4)), (0, 2), (0, 3), (1, 2), (2, 3), (3, 1)]

instance : DecidableRel champ := fun _ _ => List.instDecidableMemOfLawfulBEq _ _

theorem one_exactly : IsLeague champ ∧ ∀ k, _root_.Kings.IsKing champ k ↔ k = 0 := by
  unfold IsLeague _root_.Kings.IsKing
  decide

/-- Team 0 beats team 1. -/
abbrev two (a b : Fin 2) : Prop := a = 0 ∧ b = 1

theorem two_teams : IsLeague two ∧ ∀ k, _root_.Kings.IsKing two k ↔ k = 0 := by
  unfold IsLeague _root_.Kings.IsKing
  decide

/-- Two teams that drew: nobody has beaten anybody. This is no league. -/
theorem draw_breaks : ¬ IsLeague (fun _ _ : Fin 2 => False) ∧
    ¬ ∃ k, _root_.Kings.IsKing (fun _ _ : Fin 2 => False) k := by
  unfold IsLeague _root_.Kings.IsKing
  decide

theorem no_teams (beats : Empty → Empty → Prop) : IsLeague beats ∧ ¬ ∃ k, _root_.Kings.IsKing beats k :=
  ⟨⟨fun a => a.elim, fun a => a.elim⟩, fun ⟨k, _⟩ => k.elim⟩

/-- Teams 0, 1, 2, …, and the one with the larger number always wins. -/
theorem infinite_breaks : IsLeague (fun a b : ℕ => b < a) ∧ ¬ ∃ k, _root_.Kings.IsKing (fun a b : ℕ => b < a) k := by
  refine ⟨⟨fun a => lt_irrefl a, fun a b h => by omega⟩, ?_⟩
  rintro ⟨k, hk⟩
  rcases hk (k + 1) (by omega) with h | ⟨m, h1, h2⟩ <;> omega

end LeanBoard.Kings.Attack
