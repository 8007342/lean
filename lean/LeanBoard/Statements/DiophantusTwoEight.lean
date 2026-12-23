import Mathlib

/-!
# Statement: Diophantus, Arithmetica II.8, to split a square into two squares

Trusted: this file's hash is in `lean/statements.lock`. Proofs go in `LeanBoard/Proofs/`.
Beside this problem, in Bachet's edition of 1621, Fermat wrote his Last Theorem. Diophantus splits 16 into
(16/5)² + (12/5)² by a line through a known point of the circle. Stated for this project
(`plan/fermat-margin.md`, `research/lean/fermat-era-library.md`, statement 20).
-/

namespace DiophantusTwoEight

/-- Every rational point `(u, v)` of the circle `u² + v² = k²` other than `(-k, 0)` comes from a line through `(-k, 0)` with a
rational slope `t`, and every rational `t` gives one: `u = k (1 - t²) / (1 + t²)`, `v = 2 k t / (1 + t²)`. -/
theorem split_square (k u v : ℚ) :
    (u ^ 2 + v ^ 2 = k ^ 2 ∧ (u, v) ≠ (-k, 0)) ↔
      ((u, v) ≠ (-k, 0) ∧ ∃ t : ℚ, u = k * (1 - t ^ 2) / (1 + t ^ 2) ∧ v = 2 * k * t / (1 + t ^ 2)) := by
  sorry

/-- Diophantus' own example: `16 = (16/5)² + (12/5)²`, from the slope `t = 2`, up to the sign of `u`. -/
theorem sixteen : (12 / 5 : ℚ) ^ 2 + (16 / 5) ^ 2 = 4 ^ 2 ∧
    -(12 / 5 : ℚ) = 4 * (1 - 2 ^ 2) / (1 + 2 ^ 2) ∧ (16 / 5 : ℚ) = 2 * 4 * 2 / (1 + 2 ^ 2) := by
  sorry

end DiophantusTwoEight
