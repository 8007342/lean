import LeanBoard.Defs.Soldiers

/-!
# Conway's soldiers: rows 1 to 4 can be reached

`run A ms` plays a list of moves and stops with `none` at the first one that the rules forbid. A move `(x, y, dx, dy)`
is the jump from `(x, y)` over `(x + dx, y + dy)`. `canReach_of_run` says that such a game is one in the sense of
`Defs/Soldiers.lean`. Then Lean plays four games, with 2, 4, 8 and 20 pegs. A program of ours found the moves by a
search backwards from the end. We do not claim here that fewer pegs are not enough.
-/

open Soldiers

namespace LeanBoard.Soldiers

/-- One move, if the rules allow it. -/
def play (A : Finset (ℤ × ℤ)) : ℤ × ℤ × ℤ × ℤ → Option (Finset (ℤ × ℤ))
  | (x, y, dx, dy) =>
    if ((dx, dy) = (1, 0) ∨ (dx, dy) = (-1, 0) ∨ (dx, dy) = (0, 1) ∨ (dx, dy) = (0, -1)) ∧
      (x, y) ∈ A ∧ (x + dx, y + dy) ∈ A ∧ (x + 2 * dx, y + 2 * dy) ∉ A
    then some (insert (x + 2 * dx, y + 2 * dy) ((A.erase (x, y)).erase (x + dx, y + dy)))
    else none

/-- A list of moves. -/
def run (A : Finset (ℤ × ℤ)) : List (ℤ × ℤ × ℤ × ℤ) → Option (Finset (ℤ × ℤ))
  | [] => some A
  | m :: ms => (play A m).bind fun B => run B ms

lemma jump_of_play {A B : Finset (ℤ × ℤ)} {m : ℤ × ℤ × ℤ × ℤ} (h : play A m = some B) : Jump A B := by
  obtain ⟨x, y, dx, dy⟩ := m
  simp only [play] at h
  split at h
  · rename_i hc
    exact ⟨x, y, dx, dy, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, (Option.some.inj h).symm⟩
  · exact absurd h (by simp)

lemma reach_of_run {ms : List (ℤ × ℤ × ℤ × ℤ)} : ∀ {A B : Finset (ℤ × ℤ)}, run A ms = some B →
    Relation.ReflTransGen Jump A B := by
  induction ms with
  | nil =>
      intro A B h
      cases Option.some.inj h
      exact .refl
  | cons m ms ih =>
      intro A B h
      obtain ⟨C, hC, h⟩ := Option.bind_eq_some_iff.1 h
      exact .head (jump_of_play hC) (ih h)

/-- A game that Lean has played shows that the row can be reached. -/
theorem canReach_of_run (A : Finset (ℤ × ℤ)) (ms : List (ℤ × ℤ × ℤ × ℤ)) (p : ℤ × ℤ) (hA : ∀ p ∈ A, p.2 ≤ 0)
    (h : run A ms = some {p}) : CanReach A.card p.2 :=
  ⟨A, {p}, rfl, hA, reach_of_run h, p, Finset.mem_singleton_self p, rfl⟩

theorem row_one : CanReach 2 1 :=
  canReach_of_run {(0, -1), (0, 0)} [(0, -1, 0, 1)] (0, 1) (by decide) (by decide +kernel)

theorem row_two : CanReach 4 2 :=
  canReach_of_run {(-2, 0), (-1, 0), (0, -1), (0, 0)} [(0, -1, 0, 1), (-2, 0, 1, 0), (0, 0, 0, 1)] (0, 2)
    (by decide) (by decide +kernel)

theorem row_three : CanReach 8 3 :=
  canReach_of_run {(-2, 0), (-1, 0), (0, -3), (0, -2), (0, -1), (0, 0), (1, 0), (2, 0)}
    [(0, -1, 0, 1), (2, 0, -1, 0), (0, -3, 0, 1), (0, 0, 0, 1), (-2, 0, 1, 0), (0, -1, 0, 1), (0, 1, 0, 1)] (0, 3)
    (by decide) (by decide +kernel)

/-- The army of 20 pegs that reaches row 4. -/
def twenty : Finset (ℤ × ℤ) :=
  {(-4, 0), (-3, 0), (-2, 0), (-1, 0), (0, 0), (1, 0), (2, 0),
    (-3, -1), (-2, -1), (-1, -1), (0, -1), (1, -1), (2, -1),
    (-2, -2), (-1, -2), (0, -2), (1, -2), (2, -2),
    (-2, -3), (0, -3)}

/-- Its 19 moves. -/
def nineteenMoves : List (ℤ × ℤ × ℤ × ℤ) :=
  [(0, -1, 0, 1), (-2, 0, 1, 0), (0, -3, 0, 1), (-1, -2, 0, 1), (-3, -1, 1, 0), (-4, 0, 1, 0), (2, -2, -1, 0),
    (-2, -3, 0, 1), (-1, -1, 0, 1), (2, -1, 0, 1), (1, -1, 0, 1), (-2, -1, 0, 1), (0, 0, 0, 1), (2, 1, -1, 0),
    (0, -2, 0, 1), (0, 1, 0, 1), (-2, 1, 1, 0), (0, 0, 0, 1), (0, 2, 0, 1)]

theorem row_four : CanReach 20 4 :=
  canReach_of_run twenty nineteenMoves (0, 4) (by decide +kernel) (by decide +kernel)

end LeanBoard.Soldiers
