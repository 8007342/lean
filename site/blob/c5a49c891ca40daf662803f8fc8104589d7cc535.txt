import LeanBoard.Defs.Erdos1084

/-!
Two unit vectors `(a, b)`, `(c, d)` in the half-open upper half plane (angles in `[0°, 180°)`)
that lie in the same sector `[0°, 60°)`, `[60°, 120°)` or `[120°, 180°)` have inner product `> 1/2`.
The sector is read off the first coordinate: `> 1/2`, in `(-1/2, 1/2]`, or `≤ -1/2`.

Paper proof.
* Middle: `b², d² ≥ 3/4`, so `b * d ≥ 3/4`; and `a * c > -1/4`.
* Right: say `a ≤ c`. Then `d ≤ b`, so `a*c + b*d ≥ a*c + d² = 1 - c*(c - a)`, with
  `0 < c ≤ 1` and `c - a < 1/2`.
* Left: say `a ≤ c`. Then `b ≤ d`, so `a*c + b*d ≥ a*c + b² = 1 - (-a)*(c - a)`, with
  `-a < 1` (as `a = -1` forces `b = 0`, excluded by `hab`) and `c - a ≤ 1/2`.

Mathlib: `abs_le_of_sq_le_sq'`, `pow_le_pow_left₀`, `le_total`, `mul_self_le_mul_self`,
`abs_le_abs`, `pow_le_pow_iff_left₀`; then `nlinarith`.
-/

namespace Erdos1084

theorem sector_inner {a b c d : ℝ} (h₁ : a ^ 2 + b ^ 2 = 1) (h₂ : c ^ 2 + d ^ 2 = 1)
    (hab : 0 < b ∨ (b = 0 ∧ 0 < a)) (hcd : 0 < d ∨ (d = 0 ∧ 0 < c))
    (hr : 1 / 2 < a ↔ 1 / 2 < c) (hl : -(1 / 2) < a ↔ -(1 / 2) < c) :
    1 / 2 < a * c + b * d := by
  sorry

end Erdos1084
