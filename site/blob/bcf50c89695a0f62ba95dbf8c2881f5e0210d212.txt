import LeanBoard.Defs.Bricks
import LeanBoard.Bricks.Boxes

/-!
# Filling boxes with bricks

Proposed by Antigravity (Google). Proved by Claude (Anthropic):

* harmonic bricks: `LeanBoard/Bricks/Harmonic.lean`;
* boxes that can be filled, and the box for a brick that is not harmonic: `LeanBoard/Bricks/Boxes.lean`;
* tests: `LeanBoard/Bricks/Test.lean`.
-/

namespace Bricks

/-- **Bricks in boxes.** Fill a box with bricks of one size. All sides are whole numbers. The bricks may be turned,
but they stay parallel to the sides of the box. The easy way is to lay all bricks the same way, in straight rows. This
works if the box is a *multiple* of the brick: each side of the brick divides the side of the box in its direction.
Can turning some of the bricks fill other boxes as well?

It depends on the brick. Call it *harmonic* if of any two of its sides one divides the other, as in 1, 2, 4.

**1. A brick is harmonic exactly if every box that it fills is a multiple of it.** So for harmonic bricks nothing is
gained by turning.

**2.** Together with the easy way: a harmonic brick fills a box exactly if the box is a multiple of the brick.

**3.** A brick that is not harmonic fills some box that is not a multiple of it.

All this holds in every number `n` of dimensions: in the plane, in space, and beyond.

An example: 1, 2, 4 is harmonic, and 4 does not divide 6. So bricks of 1 by 2 by 4 cannot fill a cube of 6 by 6 by 6,
although its volume 216 is 27 times the volume 8 of a brick. Another one: 1, 2, 3 is not harmonic. Bricks of 1 by 2 by 3
fill the box of 1 by 5 by 6, and it is not a multiple, because neither 2 nor 3 divides 1 or 5. Our tests prove both
examples (`LeanBoard/Bricks/Test.lean`).

Why 3? Say that neither of the sides `u` and `v` divides the other. Lay `u` bricks in a row to a strip of `u` by
`u * v`, and `v` turned bricks to a strip of `v` by `u * v`. Together they are a box of `u + v` by `u * v`, one brick
thick in the other directions. This is the box of 1 by 5 by 6 above.

Why is it impossible for harmonic bricks? Give each cell a number, a complex root of 1, so that the numbers in every
brick add up to 0, however it is turned. If the box is not a multiple, this can be done so that the numbers in the
whole box do not add up to 0. Then the bricks cannot fill it. -/
theorem bricks (n : ℕ) (a : Fin n → ℕ) (ha : ∀ i, 0 < a i) :
    (Harmonic a ↔ ∀ A : Fin n → ℕ, (∀ i, 0 < A i) → Fills a A → IsMultiple a A) ∧
    (Harmonic a → ∀ A : Fin n → ℕ, (∀ i, 0 < A i) → (Fills a A ↔ IsMultiple a A)) ∧
    (¬ Harmonic a → ∃ A : Fin n → ℕ, (∀ i, 0 < A i) ∧ Fills a A ∧ ¬ IsMultiple a A) :=
  ⟨LeanBoard.Bricks.harmonic_iff ha, fun h _ hA => LeanBoard.Bricks.fills_iff ha hA h, LeanBoard.Bricks.exists_box ha⟩

end Bricks
