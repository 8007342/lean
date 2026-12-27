import Mathlib.Data.Finset.Card
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Defs

/-!
# Definitions: filling boxes with bricks

The number `n` of dimensions can be any: `n = 2` is the plane, `n = 3` is our space. A list of `n` whole numbers is
written as a function `Fin n → ℕ`: it gives a number for each of the `n` directions. In space, `![1, 2, 4]` are the
sides 1, 2 and 4.

A box is made of cells, unit cubes in space. A cell `x` is named by its position in each direction, counted from 0. So
the box with the sides `A` has the cells `x` with `x i < A i` in every direction `i`. -/

namespace Bricks

variable {n : ℕ}

/-- The set of cells `B` is one **brick** with the sides `a`. It may be turned: `σ` says which side of the brick
points in which direction (`Equiv.Perm` is a way to reorder). The brick begins at the cell `p`. In the direction `i`
it takes up `a (σ i)` cells, starting with `p i`. -/
def IsBrick (a : Fin n → ℕ) (B : Finset (Fin n → ℕ)) : Prop :=
  ∃ (σ : Equiv.Perm (Fin n)) (p : Fin n → ℕ), ∀ x, x ∈ B ↔ ∀ i, p i ≤ x i ∧ x i < p i + a (σ i)

/-- Bricks with the sides `a` **fill** the box with the sides `A`. There is a set `T` such that

* everything in `T` is a brick with the sides `a`;
* no brick sticks out of the box;
* every cell of the box is in exactly one brick. So there is no gap and no overlap. -/
def Fills (a A : Fin n → ℕ) : Prop :=
  ∃ T : Finset (Finset (Fin n → ℕ)), (∀ B ∈ T, IsBrick a B) ∧ (∀ B ∈ T, ∀ x ∈ B, ∀ i, x i < A i) ∧
    ∀ x, (∀ i, x i < A i) → ∃! B, B ∈ T ∧ x ∈ B

/-- The box `A` is a **multiple** of the brick `a`: the brick can be turned so that each of its sides divides the side
of the box in the same direction. Then the bricks can all lie the same way, in straight rows. -/
def IsMultiple (a A : Fin n → ℕ) : Prop := ∃ σ : Equiv.Perm (Fin n), ∀ i, a (σ i) ∣ A i

/-- The brick `a` is **harmonic**: of any two of its sides, one divides the other. So its sides, in order of size,
divide each other in a chain, as in 1, 2, 4. The brick with the sides 1, 2, 3 is not harmonic. -/
def Harmonic (a : Fin n → ℕ) : Prop := ∀ i j, a i ∣ a j ∨ a j ∣ a i

end Bricks
