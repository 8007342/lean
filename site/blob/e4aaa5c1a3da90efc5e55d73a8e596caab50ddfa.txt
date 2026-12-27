import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.Prod

/-!
# Definitions: Lights Out

The lamps are the points of a finite graph. Two lamps are neighbours if there is an edge between them. A position says
for each lamp if it is lit (`true`) or not (`false`).
-/

namespace LightsOut

variable {V : Type} [DecidableEq V]

/-- **One press** on the lamp `v`: the lamp `v` itself and all its neighbours change. A lit lamp goes out, and a dark
one goes on. All other lamps stay as they are. -/
def press (G : SimpleGraph V) [DecidableRel G.Adj] (b : V → Bool) (v : V) : V → Bool :=
  fun w => if w = v ∨ G.Adj v w then !b w else b w

/-- **Press the lamps of a list**, one after the other. A lamp may be in the list more than once. -/
def play (G : SimpleGraph V) [DecidableRel G.Adj] (b : V → Bool) (l : List V) : V → Bool :=
  l.foldl (press G) b

/-- The position `b` **can be switched off**: after some list of presses no lamp is lit. -/
def CanSwitchOff (G : SimpleGraph V) [DecidableRel G.Adj] (b : V → Bool) : Prop :=
  ∃ l : List V, play G b l = fun _ => false

/-- The **square board** with `n` rows of `n` lamps, counted from 0. Two lamps are neighbours if they stand next to each
other in the same row or in the same column. -/
def board (n : ℕ) : SimpleGraph (Fin n × Fin n) where
  Adj p q := (p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val)) ∨
    (p.2 = q.2 ∧ (p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val))
  symm := ⟨fun p q h => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun p h => by omega⟩

instance (n : ℕ) : DecidableRel (board n).Adj := fun p q =>
  inferInstanceAs (Decidable ((p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val)) ∨
    (p.2 = q.2 ∧ (p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val))))

/-- A set of lamps, drawn as a picture: `1` for a lamp of the set, `0` for the others. -/
def drawn (n : ℕ) (rows : List (List ℕ)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => (rows.getD p.1 []).getD p.2 0 = 1

/-- The four patterns for the board with 4 rows. -/
def patterns4 : List (Finset (Fin 4 × Fin 4)) :=
  [drawn 4 [[0, 1, 1, 1],
            [1, 0, 1, 0],
            [1, 1, 0, 0],
            [1, 0, 0, 0]],
   drawn 4 [[1, 1, 0, 1],
            [0, 0, 0, 1],
            [1, 1, 1, 0],
            [0, 1, 0, 0]],
   drawn 4 [[1, 0, 1, 1],
            [1, 0, 0, 0],
            [0, 1, 1, 1],
            [0, 0, 1, 0]],
   drawn 4 [[1, 1, 1, 0],
            [0, 1, 0, 1],
            [0, 0, 1, 1],
            [0, 0, 0, 1]]]

/-- The two patterns for the board with 5 rows. -/
def patterns5 : List (Finset (Fin 5 × Fin 5)) :=
  [drawn 5 [[0, 1, 1, 1, 0],
            [1, 0, 1, 0, 1],
            [1, 1, 0, 1, 1],
            [1, 0, 1, 0, 1],
            [0, 1, 1, 1, 0]],
   drawn 5 [[1, 0, 1, 0, 1],
            [1, 0, 1, 0, 1],
            [0, 0, 0, 0, 0],
            [1, 0, 1, 0, 1],
            [1, 0, 1, 0, 1]]]

/-- The number of lit lamps in the set `Q` is **even**. -/
def EvenIn {n : ℕ} (b : Fin n × Fin n → Bool) (Q : Finset (Fin n × Fin n)) : Prop :=
  Even (Q.filter fun p => b p = true).card

end LightsOut
