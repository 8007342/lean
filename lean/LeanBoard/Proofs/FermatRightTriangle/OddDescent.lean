import Mathlib

namespace FermatRightTriangle

/-- Descent when `y` is odd: `(x²)² = (y²)² + z²` is a primitive Pythagorean triple, so `x² = m² + n²` and
`y² = m² - n²`, and then `m⁴ - n⁴ = (xy)²` with `0 < |m| < |x|`. -/
theorem descent_odd {x y z : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (hc : IsCoprime x y) (hodd : Odd y)
    (h : x ^ 4 - y ^ 4 = z ^ 2) :
    ∃ x' y' z' : ℤ, x' ≠ 0 ∧ y' ≠ 0 ∧ z' ≠ 0 ∧ x'.natAbs < x.natAbs ∧ x' ^ 4 - y' ^ 4 = z' ^ 2 := by
  sorry

end FermatRightTriangle
