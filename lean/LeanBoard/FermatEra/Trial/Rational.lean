import LeanBoard.FermatEra.Library.Books

/-!
# Trial 1, target 1: fractions and whole numbers are the same question

Mathlib's `ℚ` is refused by the era list (`Rat`, `Rat.num`, `Rat.den`, the casts `Int.cast_*`: attempt 1 in the
journal). So a fraction is written as the period wrote it, a pair of whole numbers `a / b` with `b ≠ 0`, and the
equation `(a/b)ⁿ + (c/d)ⁿ = (e/f)ⁿ` as the period cleared it: `aⁿ dⁿ fⁿ + cⁿ bⁿ fⁿ = eⁿ bⁿ dⁿ`.
-/

namespace LeanBoard.FermatEra.Trial

/-- `(a/b)ⁿ + (c/d)ⁿ = (e/f)ⁿ` with the denominators cleared. -/
def FracSol (n : ℕ) (a b c d e f : ℤ) : Prop :=
  a ^ n * d ^ n * f ^ n + c ^ n * b ^ n * f ^ n = e ^ n * b ^ n * d ^ n

/-- Nonzero fractions with `xⁿ + yⁿ = zⁿ` exist iff nonzero whole numbers do. -/
theorem frac_iff_int (n : ℕ) :
    (∃ a b c d e f : ℤ, a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧ e ≠ 0 ∧ f ≠ 0 ∧ FracSol n a b c d e f) ↔
      (∃ x y z : ℤ, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ x ^ n + y ^ n = z ^ n) := by
  constructor
  · rintro ⟨a, b, c, d, e, f, ha, hb, hc, hd, he, hf, h⟩
    refine ⟨a * d * f, c * b * f, e * b * d, mul_ne_zero (mul_ne_zero ha hd) hf,
      mul_ne_zero (mul_ne_zero hc hb) hf, mul_ne_zero (mul_ne_zero he hb) hd, ?_⟩
    unfold FracSol at h
    have e1 : (a * d * f) ^ n = a ^ n * d ^ n * f ^ n := by ring
    have e2 : (c * b * f) ^ n = c ^ n * b ^ n * f ^ n := by ring
    have e3 : (e * b * d) ^ n = e ^ n * b ^ n * d ^ n := by ring
    rw [e1, e2, e3]
    exact h
  · rintro ⟨x, y, z, hx, hy, hz, h⟩
    refine ⟨x, 1, y, 1, z, 1, hx, by decide, hy, by decide, hz, by decide, ?_⟩
    unfold FracSol
    have e1 : x ^ n * 1 ^ n * 1 ^ n = x ^ n := by ring
    have e2 : y ^ n * 1 ^ n * 1 ^ n = y ^ n := by ring
    have e3 : z ^ n * 1 ^ n * 1 ^ n = z ^ n := by ring
    rw [e1, e2, e3]
    exact h

end LeanBoard.FermatEra.Trial
