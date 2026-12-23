import Mathlib

namespace FermatRightTriangle

/-- Descent when `y` is odd: `(x²)² = (y²)² + z²` is a primitive Pythagorean triple, so `x² = m² + n²` and
`y² = m² - n²`, and then `m⁴ - n⁴ = (xy)²` with `0 < |m| < |x|`. -/
theorem descent_odd {x y z : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (hc : IsCoprime x y) (hodd : Odd y)
    (h : x ^ 4 - y ^ 4 = z ^ 2) :
    ∃ x' y' z' : ℤ, x' ≠ 0 ∧ y' ≠ 0 ∧ z' ≠ 0 ∧ x'.natAbs < x.natAbs ∧ x' ^ 4 - y' ^ 4 = z' ^ 2 := by
  have hc4 : IsCoprime (y ^ 4) (x ^ 4) := hc.symm.pow
  have h1 : IsCoprime ((y ^ 2) ^ 2) (z ^ 2) := by
    rw [← h]
    have := hc4.add_mul_left_right (-1)
    convert this using 1 <;> ring
  have h2 : IsCoprime (y ^ 2) z := (IsCoprime.pow_iff two_pos two_pos).1 h1
  have hpt : PythagoreanTriple (y ^ 2) z (x ^ 2) := by
    unfold PythagoreanTriple; linear_combination (-1 : ℤ) * h
  have hpar : y ^ 2 % 2 = 1 := Int.odd_iff.1 (hodd.pow)
  have hpos : 0 < x ^ 2 := by positivity
  obtain ⟨m, n, hy2, hz2, hx2, -, -, -⟩ :=
    PythagoreanTriple.coprime_classification' hpt (Int.isCoprime_iff_gcd_eq_one.1 h2) hpar hpos
  have hn : n ≠ 0 := by rintro rfl; apply hz; rw [hz2]; ring
  have hm : m ≠ 0 := by rintro rfl; apply hz; rw [hz2]; ring
  refine ⟨m, n, x * y, hm, hn, mul_ne_zero hx hy, ?_, ?_⟩
  · rw [Int.natAbs_lt_iff_sq_lt, hx2]
    have : 0 < n ^ 2 := by positivity
    linarith
  · have : (x * y) ^ 2 = x ^ 2 * y ^ 2 := by ring
    rw [this, hx2, hy2]; ring

end FermatRightTriangle
