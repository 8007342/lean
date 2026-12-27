import LeanBoard.Scherrer.Regular
import Mathlib.NumberTheory.Niven

/-!
# A second proof: only squares have corners that are fractions

An independent check of `eq_four_of_rational`. It uses no descent, no common denominator and nothing from the theorem in
`Polygon.lean`. Both proofs use `isRegularPolygon_iff`, the step from the definition to turns.

Let `e` and `f` be two sides in a row, as arrows, and `t` the turn between them. Then `e·f = |e|² cos t` and
`e×f = |e|² sin t`. So with fractions as coordinates, `cos t` and `sin t` are both fractions. And `t` is a rational part
of `π`. By Niven's theorem, which is in Mathlib, both are among `0`, `±1/2`, `±1`. Their squares add up to 1, so one of
them is 0. With three or more corners it is a quarter turn. Stars need no extra step.
-/

open LatticePolygons

namespace LeanBoard.Scherrer

/-- If an arrow with fractions as coordinates is turned into another such arrow, then the cosine `x` and the sine `y` of
the turn are fractions. -/
lemma turn_rational {x y : ℝ} {a b c d : ℚ} (h0 : a ≠ 0 ∨ b ≠ 0) (h1 : x * a - y * b = c) (h2 : x * b + y * a = d) :
    (∃ q : ℚ, x = q) ∧ ∃ q : ℚ, y = q := by
  have h : a ^ 2 + b ^ 2 ≠ 0 := by
    rcases h0 with h | h
    · have := pow_pos (abs_pos.2 h) 2
      rw [sq_abs] at this
      positivity
    · have := pow_pos (abs_pos.2 h) 2
      rw [sq_abs] at this
      positivity
  have hR : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 ≠ 0 := by exact_mod_cast h
  refine ⟨⟨(c * a + d * b) / (a ^ 2 + b ^ 2), ?_⟩, ⟨(d * a - c * b) / (a ^ 2 + b ^ 2), ?_⟩⟩
  · push_cast
    rw [eq_div_iff hR, ← h1, ← h2]
    ring
  · push_cast
    rw [eq_div_iff hR, ← h1, ← h2]
    ring

/-- A turn that is back after `n ≥ 3` times and not before, with cosine and sine both fractions, is a quarter turn. -/
lemma eq_four_of_turn {n : ℕ} (hn : 3 ≤ n) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) (hx : ∃ q : ℚ, ζ.re = q)
    (hy : ∃ q : ℚ, ζ.im = q) : n = 4 := by
  haveI : NeZero n := ⟨by omega⟩
  obtain ⟨i, -, hi⟩ := (Complex.isPrimitiveRoot_exp n (by omega)).eq_pow_of_pow_eq_one hζ.pow_eq_one
  have e : ζ = Complex.exp ((((2 * i / n : ℚ) : ℝ) * Real.pi : ℝ) * Complex.I) := by
    rw [← hi, ← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have ex : ζ.re = Real.cos (((2 * i / n : ℚ) : ℝ) * Real.pi) := by rw [e, Complex.exp_ofReal_mul_I_re]
  have ey : ζ.im = Real.sin (((2 * i / n : ℚ) : ℝ) * Real.pi) := by rw [e, Complex.exp_ofReal_mul_I_im]
  have nx := niven ⟨_, rfl⟩ (ex ▸ hx)
  have ny := niven_sin ⟨_, rfl⟩ (ey ▸ hy)
  rw [← ex] at nx
  rw [← ey] at ny
  have one : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by rw [ex, ey, Real.cos_sq_add_sin_sq]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at nx ny
  have key : ζ.re = 0 ∨ ζ.im = 0 := by
    rcases nx with h | h | h | h | h <;> rcases ny with h' | h' | h' | h' | h' <;> rw [h, h'] at one <;>
      first | exact Or.inl h | exact Or.inr h' | (exfalso; norm_num at one)
  have h4 : ζ ^ 4 = 1 := by
    have hz : ζ = ⟨ζ.re, ζ.im⟩ := rfl
    have h2 : ζ ^ 2 = ((ζ.re ^ 2 - ζ.im ^ 2 : ℝ) : ℂ) := by
      apply Complex.ext
      · simp [sq]
      · rcases key with h | h <;> simp [sq, h]
    have h3 : (ζ.re ^ 2 - ζ.im ^ 2) ^ 2 = 1 := by
      rcases key with h | h <;> rw [h] at one ⊢ <;> nlinarith
    rw [show ζ ^ 4 = (ζ ^ 2) ^ 2 by ring, h2, ← Complex.ofReal_pow, h3, Complex.ofReal_one]
  have hd := hζ.dvd_of_pow_eq_one 4 h4
  have := Nat.le_of_dvd (by norm_num) hd
  interval_cases n
  · norm_num at hd
  · rfl

/-- **Only squares have corners with fractions as coordinates**, by Niven's theorem. The same statement as
`eq_four_of_rational`. -/
theorem eq_four_by_niven {n : ℕ} [NeZero n] {v : Fin n → E} (h : IsRegularPolygon v)
    (hq : ∀ k i, ∃ q : ℚ, v k i = q) : n = 4 := by
  obtain ⟨hn, c, z, ζ, hz, hζ, hv⟩ := (isRegularPolygon_iff v).1 h
  choose q hq using hq
  have h0 := hv ⟨0, by omega⟩
  have h1 := hv ⟨1, by omega⟩
  have h2 := hv ⟨2, by omega⟩
  simp only [pow_zero, pow_one, one_mul] at h0 h1 h2
  generalize (⟨0, _⟩ : Fin n) = k0 at h0
  generalize (⟨1, _⟩ : Fin n) = k1 at h1
  generalize (⟨2, _⟩ : Fin n) = k2 at h2
  -- the second side is the first one, turned by `ζ`
  have turn : ζ * (toC (v k1) - toC (v k0)) = toC (v k2) - toC (v k1) := by
    rw [h0, h1, h2]
    ring
  have ne : toC (v k1) - toC (v k0) ≠ 0 := by
    rw [h0, h1, show c + ζ * z - (c + z) = (ζ - 1) * z by ring]
    exact mul_ne_zero (sub_ne_zero.2 (hζ.ne_one (by omega))) hz
  have hr := congrArg Complex.re turn
  have hi := congrArg Complex.im turn
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, toC, hq] at hr hi
  have ne' : q k1 0 - q k0 0 ≠ 0 ∨ q k1 1 - q k0 1 ≠ 0 := by
    by_contra hc
    push Not at hc
    apply ne
    apply Complex.ext
    · simp only [Complex.sub_re, toC, hq, Complex.zero_re]
      exact_mod_cast hc.1
    · simp only [Complex.sub_im, toC, hq, Complex.zero_im]
      exact_mod_cast hc.2
  obtain ⟨hx, hy⟩ := turn_rational (x := ζ.re) (y := ζ.im) (c := q k2 0 - q k1 0) (d := q k2 1 - q k1 1) ne'
    (by push_cast; exact hr) (by push_cast; exact hi)
  exact eq_four_of_turn hn hζ hx hy

end LeanBoard.Scherrer
