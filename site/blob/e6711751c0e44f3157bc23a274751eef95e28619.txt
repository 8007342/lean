import Mathlib

/-!
# Statement: Fermat's right-triangle theorem, `x⁴ - y⁴ = z²` has no solution in nonzero integers

Trusted: this file's hash is in `lean/statements.lock`. Proofs go in `LeanBoard/Proofs/`.
Fermat proved it by infinite descent, in a note on Diophantus' Arithmetica printed in 1670. It is equivalent to: no
right triangle with whole sides has an area that is a square. Stated for this project
(`research/lean/fermat-last-theorem.md`, section 4).
-/

namespace FermatRightTriangle

/-- There are no nonzero integers `x`, `y`, `z` with `x⁴ - y⁴ = z²`. -/
theorem not_fourth_sub_fourth_eq_sq {x y z : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    x ^ 4 - y ^ 4 ≠ z ^ 2 := by
  sorry

end FermatRightTriangle
