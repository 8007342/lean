import Mathlib.Data.Finset.Prod

/-!
# Definitions: peg solitaire

A hole is a pair `(r, c)`: row `r` and column `c`, both counted from 0 to 6. The middle of the board is `(3, 3)`.
-/

namespace PegSolitaire

/-- The **English board**: 33 holes in the shape of a cross. A hole of the 7 by 7 square belongs to it if its row or its
column is one of the three middle ones, 2, 3 and 4.
```
    o o o
    o o o
o o o o o o o
o o o o o o o
o o o o o o o
    o o o
    o o o
``` -/
def english : Finset (ℕ × ℕ) :=
  (Finset.range 7 ×ˢ Finset.range 7).filter fun h => (2 ≤ h.1 ∧ h.1 ≤ 4) ∨ (2 ≤ h.2 ∧ h.2 ≤ 4)

/-- The **French board**: the English one with four more holes, 37 in all.
```
    o o o
  o o o o o
o o o o o o o
o o o o o o o
o o o o o o o
  o o o o o
    o o o
``` -/
def french : Finset (ℕ × ℕ) := english ∪ {(1, 1), (1, 5), (5, 1), (5, 5)}

/-- `a`, `b`, `c` are three holes next to each other in a straight line, in this order: to the right, to the left,
down or up. Never diagonally. -/
def InLine (a b c : ℕ × ℕ) : Prop :=
  (b.1 = a.1 ∧ c.1 = a.1 ∧ (b.2 = a.2 + 1 ∧ c.2 = a.2 + 2 ∨ a.2 = b.2 + 1 ∧ a.2 = c.2 + 2)) ∨
  (b.2 = a.2 ∧ c.2 = a.2 ∧ (b.1 = a.1 + 1 ∧ c.1 = a.1 + 2 ∨ a.1 = b.1 + 1 ∧ a.1 = c.1 + 2))

/-- **One jump** on the board `B`. `P` is the set of holes with a peg before it, and `Q` the set after it. The peg in
`a` jumps over the peg next to it in `b`, into the hole `c` behind it. `c` belongs to the board and is empty. The peg
in `b` is taken away. -/
def Jump (B P Q : Finset (ℕ × ℕ)) : Prop :=
  ∃ a b c, InLine a b c ∧ a ∈ P ∧ b ∈ P ∧ c ∈ B ∧ c ∉ P ∧ Q = insert c ((P.erase a).erase b)

/-- `Reach B P Q`: from the pegs `P` one can come to the pegs `Q` by jumps, one after the other. No jump at all is
allowed too. -/
inductive Reach (B P : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) → Prop
  | start : Reach B P P
  | jump {Q R : Finset (ℕ × ℕ)} : Reach B P Q → Jump B Q R → Reach B P R

/-- At the start only the hole `s` is empty, and all others have a peg. One can play so that a single peg is left, and
it stands in `q`. -/
def CanEnd (B : Finset (ℕ × ℕ)) (s q : ℕ × ℕ) : Prop := Reach B (B.erase s) {q}

end PegSolitaire
