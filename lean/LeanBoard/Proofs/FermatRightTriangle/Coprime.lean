import Mathlib

namespace FermatRightTriangle

/-- A solution in nonzero integers gives one with `x` and `y` coprime and `|x|` no larger: divide by their gcd. -/
theorem exists_coprime {x y z : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (h : x ^ 4 - y ^ 4 = z ^ 2) :
    ∃ x' y' z' : ℤ, x' ≠ 0 ∧ y' ≠ 0 ∧ z' ≠ 0 ∧ IsCoprime x' y' ∧ x'.natAbs ≤ x.natAbs ∧
      x' ^ 4 - y' ^ 4 = z' ^ 2 := by
  sorry

end FermatRightTriangle
