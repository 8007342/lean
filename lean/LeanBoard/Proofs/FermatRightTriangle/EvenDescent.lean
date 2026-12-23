import Mathlib

namespace FermatRightTriangle

/-- Descent when `y` is even: `x² = m² + n²` and `y² = 2mn` with `m`, `n` coprime, so one of them is `2u²` and the other
`v²`; then `x² = v⁴ + 4u⁴` is a primitive triple, `v² = p² - q²`, `u² = pq`, `p = r²`, `q = s²`, and `r⁴ - s⁴ = v²`
with `0 < |r| < |x|`. -/
theorem descent_even {x y z : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (hc : IsCoprime x y) (heven : Even y)
    (h : x ^ 4 - y ^ 4 = z ^ 2) :
    ∃ x' y' z' : ℤ, x' ≠ 0 ∧ y' ≠ 0 ∧ z' ≠ 0 ∧ x'.natAbs < x.natAbs ∧ x' ^ 4 - y' ^ 4 = z' ^ 2 := by
  sorry

end FermatRightTriangle
