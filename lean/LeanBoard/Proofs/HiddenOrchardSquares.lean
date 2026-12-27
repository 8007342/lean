import LeanBoard.Orchard.Hidden

/-!
# Hidden squares in the orchard

The proof is by Antigravity (Google), in `LeanBoard/Orchard/Hidden.lean`. Give each of the `k²` trees its own prime
number. The Chinese remainder theorem finds a place `(x, y)` for the square such that the prime of a tree divides both
of its coordinates. Divide them by this prime, and you have a nearer tree on the same line. Claude (Anthropic)
attacked the proof; the hostile tests are in `LeanBoard/Orchard/Attack.lean`. `LeanBoard/Orchard/Cube.lean` has more:
a bound for how far out the square is, and hidden cubes in every number of directions.

The mathematics is a textbook theorem: T. M. Apostol, *Introduction to Analytic Number Theory*, 1976, theorem 5.29, as
cited in arXiv 1710.04554. We found no earlier Lean proof on 27 December 2026
(`research/lean/orchard-anning-prior-art.md`).
-/

namespace Orchard

/-- **Hidden squares in the orchard.** A tree stands at every point `(x, y)` with whole numbers `x` and `y` from 1 on.
The trees are as thin as points. You stand at `(0, 0)`. A tree is hidden if a nearer tree stands on the same straight
line from you. **For every number `k` there is a square of trees, `k` along each side, and you can see none of them.**

The last line says it so that you can check it with a pencil. The tree at `(x + i, y + j)` is hidden by the tree at
`(a, b)`: this one is nearer, and it is on the same line, because `a / b` is the same as `(x + i) / (y + j)`. For
`k = 2` the nearest such square has its first corner at `(14, 20)`: the trees `(14, 20)`, `(14, 21)`, `(15, 20)` and
`(15, 21)` are behind `(7, 10)`, `(2, 3)`, `(3, 4)` and `(5, 7)` (`LeanBoard/Orchard/Attack.lean`).

Most trees can be seen all the same. In a large square that begins where you stand, about 61 of 100 can be seen; the
share comes near to `6 / π²` (Hardy and Wright, *An Introduction to the Theory of Numbers*, theorem 332). That is not
proved here. The theorem does not say either how far out the hidden square is. -/
theorem hidden_orchard_squares (k : ℕ) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ ∀ i < k, ∀ j < k,
      ∃ a b : ℕ, 0 < a ∧ a < x + i ∧ 0 < b ∧ b < y + j ∧ a * (y + j) = b * (x + i) :=
  LeanBoard.Orchard.exists_hidden_square k

end Orchard
