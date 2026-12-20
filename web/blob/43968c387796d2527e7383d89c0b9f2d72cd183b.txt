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

private lemma right_aux {a b c d : ℝ} (h₁ : a ^ 2 + b ^ 2 = 1) (h₂ : c ^ 2 + d ^ 2 = 1)
    (hb : 0 ≤ b) (hd : 0 ≤ d) (ha : 1 / 2 < a) (hac : a ≤ c) : 1 / 2 < a * c + b * d := by
  have hdb : d ≤ b := by
    by_contra h
    push_neg at h
    nlinarith
  have hc1 : c ≤ 1 := by nlinarith
  have hca : c - a < 1 / 2 := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hdb hd, mul_pos (show 0 < c by linarith) (show 0 < 1/2 - (c - a) by linarith)]

private lemma left_aux {a b c d : ℝ} (h₁ : a ^ 2 + b ^ 2 = 1) (h₂ : c ^ 2 + d ^ 2 = 1)
    (hb : 0 < b) (hd : 0 ≤ d) (hc : c ≤ -(1 / 2)) (hac : a ≤ c) : 1 / 2 < a * c + b * d := by
  have hbd : b ≤ d := by
    by_contra h
    push_neg at h
    nlinarith
  have ha1 : -1 < a := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hbd hb.le, mul_nonneg (show 0 ≤ -a by linarith) (show 0 ≤ c - a by linarith),
    mul_pos (show 0 < 1 + a by linarith) (show 0 < 1 / 2 - (c - a) + 1 by linarith)]

theorem sector_inner {a b c d : ℝ} (h₁ : a ^ 2 + b ^ 2 = 1) (h₂ : c ^ 2 + d ^ 2 = 1)
    (hab : 0 < b ∨ (b = 0 ∧ 0 < a)) (hcd : 0 < d ∨ (d = 0 ∧ 0 < c))
    (hr : 1 / 2 < a ↔ 1 / 2 < c) (hl : -(1 / 2) < a ↔ -(1 / 2) < c) :
    1 / 2 < a * c + b * d := by
  have hb : 0 ≤ b := by rcases hab with h | ⟨h, _⟩ <;> linarith
  have hd : 0 ≤ d := by rcases hcd with h | ⟨h, _⟩ <;> linarith
  by_cases h1 : 1 / 2 < a
  · have h1c := hr.1 h1
    rcases le_total a c with h | h
    · exact right_aux h₁ h₂ hb hd h1 h
    · have := right_aux h₂ h₁ hd hb h1c h
      linarith
  · have h1c : ¬ 1 / 2 < c := fun h => h1 (hr.2 h)
    push_neg at h1 h1c
    by_cases h2 : -(1 / 2) < a
    · have h2c := hl.1 h2
      have hb' : 0 < b := by
        rcases hab with h | ⟨h, h'⟩
        · exact h
        · subst h; nlinarith
      have hd' : 0 < d := by
        rcases hcd with h | ⟨h, h'⟩
        · exact h
        · subst h; nlinarith
      have hb2 : 3 / 4 ≤ b ^ 2 := by nlinarith
      have hd2 : 3 / 4 ≤ d ^ 2 := by nlinarith
      have : 3 / 4 ≤ b * d := by
        by_contra h
        push_neg at h
        have hp := mul_pos hb' hd'
        have : (b * d) ^ 2 < (3 / 4) ^ 2 := by nlinarith
        nlinarith [mul_le_mul hb2 hd2 (by norm_num) (by positivity)]
      nlinarith
    · have h2c : ¬ -(1 / 2) < c := fun h => h2 (hl.2 h)
      push_neg at h2 h2c
      have hb' : 0 < b := by
        rcases hab with h | ⟨h, h'⟩
        · exact h
        · linarith
      have hd' : 0 < d := by
        rcases hcd with h | ⟨h, h'⟩
        · exact h
        · linarith
      rcases le_total a c with h | h
      · exact left_aux h₁ h₂ hb' hd h2c h
      · have := left_aux h₂ h₁ hd' hb h2 h
        linarith

end Erdos1084
