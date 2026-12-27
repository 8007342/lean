import LeanBoard.Soldiers.Weights
import LeanBoard.Soldiers.Moves

/-!
# Tests for Conway's soldiers

* `jump_card`: every move costs exactly one peg.
* `over_empty`: a peg alone cannot move. So a jump over an empty square is no move.
* `onto_peg`: with three pegs in a row, the first cannot jump onto the third.
* `down_and_sideways`: pegs may jump down, left and right too.
* `row_four_not_five`: the army of 20 pegs reaches row 4, and neither it nor any other reaches row 5.
* `keep_reaches_five`: if the jumped peg stays on the board, two pegs reach row 5 in five moves. So the rule that it
  goes is needed.
* `half_plane_has_weight`: the sum of all weights in the form with `∑'`.

Not covered: armies with infinitely many pegs. An army is a finite set here.
-/

open Soldiers

namespace LeanBoard.Soldiers.Test

theorem jump_card {A B : Finset (ℤ × ℤ)} (h : Jump A B) : B.card + 1 = A.card := by
  obtain ⟨x, y, dx, dy, hd, hp, hq, hz, rfl⟩ := h
  have hne : (x + dx, y + dy) ≠ (x, y) := fun h => by
    simp only [Prod.mk.injEq] at h hd
    omega
  have hq' := Finset.mem_erase.2 ⟨hne, hq⟩
  rw [Finset.card_insert_of_notMem fun h => hz (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)),
    Finset.card_erase_add_one hq', Finset.card_erase_add_one hp]

theorem over_empty (p : ℤ × ℤ) (B : Finset (ℤ × ℤ)) : ¬ Jump {p} B := by
  rintro ⟨x, y, dx, dy, hd, hp, hq, -, -⟩
  rw [Finset.mem_singleton] at hp hq
  have h := hp.trans hq.symm
  simp only [Prod.mk.injEq] at h hd
  omega

theorem onto_peg : ¬ Jump {(0, 0), (1, 0), (2, 0)} {(2, 0)} := fun h => absurd (jump_card h) (by decide)

/-- The same for the program that plays the games: it refuses this jump. -/
theorem onto_peg_play : play {(0, 0), (1, 0), (2, 0)} (0, 0, 1, 0) = none := by decide

theorem down_and_sideways : Jump {(0, 1), (0, 0)} {(0, -1)} ∧ Jump {(0, 0), (1, 0)} {(2, 0)} ∧
    Jump {(0, 0), (-1, 0)} {(-2, 0)} :=
  ⟨⟨0, 1, 0, -1, by decide, by decide, by decide, by decide, by decide⟩,
    ⟨0, 0, 1, 0, by decide, by decide, by decide, by decide, by decide⟩,
    ⟨0, 0, -1, 0, by decide, by decide, by decide, by decide, by decide⟩⟩

theorem row_four_not_five : CanReach 20 4 ∧ ∀ m, ¬ CanReach m 5 := ⟨row_four, fun m => not_reach m le_rfl⟩

/-- The game with another rule: the jumped peg stays. -/
def JumpKeep (A B : Finset (ℤ × ℤ)) : Prop :=
  ∃ x y dx dy : ℤ, ((dx, dy) = (1, 0) ∨ (dx, dy) = (-1, 0) ∨ (dx, dy) = (0, 1) ∨ (dx, dy) = (0, -1)) ∧
    (x, y) ∈ A ∧ (x + dx, y + dy) ∈ A ∧ (x + 2 * dx, y + 2 * dy) ∉ A ∧
    B = insert (x + 2 * dx, y + 2 * dy) (A.erase (x, y))

theorem keep_reaches_five : Relation.ReflTransGen JumpKeep {(0, -1), (0, 0)} {(0, 4), (0, 5)} :=
  .head (b := {(0, 0), (0, 1)}) ⟨0, -1, 0, 1, by decide, by decide, by decide, by decide, by decide⟩ <|
  .head (b := {(0, 1), (0, 2)}) ⟨0, 0, 0, 1, by decide, by decide, by decide, by decide, by decide⟩ <|
  .head (b := {(0, 2), (0, 3)}) ⟨0, 1, 0, 1, by decide, by decide, by decide, by decide, by decide⟩ <|
  .head (b := {(0, 3), (0, 4)}) ⟨0, 2, 0, 1, by decide, by decide, by decide, by decide, by decide⟩ <|
  .single ⟨0, 3, 0, 1, by decide, by decide, by decide, by decide, by decide⟩

theorem half_plane_has_weight (a : ℤ) : ∑' p : {p : ℤ × ℤ // p.2 ≤ 0}, weight (a, 5) p = 1 :=
  (half_plane_weighs_one a).tsum_eq

end LeanBoard.Soldiers.Test
