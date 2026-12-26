import LeanBoard.FermatEra.Trial.Reduce
import LeanBoard.FermatEra.Trial.Four

/-!
# Trial 1, target 4: the odd primes, attempted

**Not a proof of the odd prime case.** What is proved here, under the era list:

1. `flt_of_odd_primes`: with `flt_four`, the whole theorem from `n = 3` on follows from the odd primes alone.
2. `flt_of_primitive`: it is enough to refute solutions with `x`, `y` prime to one another (Euclid VII.2).
3. `odd_pow_add_factor`: `x^(2k+1) + y^(2k+1) = (x + y) · S_k(x, y)`, the period's factorisation.
4. `oddSum_mod`, `common_dvd_factors`: `S_k ≡ (2k+1) y^(2k) (mod x + y)`, so a common measure of the two factors
   measures `(2k+1) y^(2k)`; with `x`, `y` prime to one another, only the exponent can be common.
5. `flt_three_case_one`: `x³ + y³ ≠ z³` when 3 measures none of them (`NotMul3`) (cubes are `±1` mod 9).
6. `flt_five_eleven`: if `x⁵ + y⁵ = z⁵` then 11 measures one of them (fifth powers are `±1` mod 11; Sophie Germain's
   auxiliary prime `2·5 + 1`).

Where it breaks is recorded in the journal (`lean/journal/fermat-margin/trial-1/attempts.md`).
-/

namespace LeanBoard.FermatEra.Trial

open LeanBoard.FermatEra.Library

/-! ## 1. The reduction to the odd primes, with the exponent 4 done -/

/-- If the theorem holds for every odd prime, it holds for every exponent from 3 on. -/
theorem flt_of_odd_primes (hp : ∀ p, EPrime p → (∃ s, p = 2 * s + 1) → FLT p) : ∀ n, 3 ≤ n → FLT n :=
  flt_of_four_and_odd_primes flt_four hp

/-! ## 2. Primitive solutions -/

/-- It is enough to refute solutions with `x`, `y` prime to one another. -/
theorem flt_of_primitive {n : ℕ} (hn : n ≠ 0)
    (h : ∀ x y z : ℤ, x ≠ 0 → y ≠ 0 → z ≠ 0 → Int.gcd x y = 1 → x ^ n + y ^ n ≠ z ^ n) : FLT n := by
  intro x y z hx hy hz heq
  obtain ⟨g, a, b, hg, rfl, rfl, hab⟩ := euclid_VII_2_reduce (b := y) hx
  have hg0 : g ≠ 0 := hg.ne'
  have hdvd : g ∣ z := by
    have : g ^ n ∣ z ^ n := ⟨a ^ n + b ^ n, by rw [← heq]; ring⟩
    exact (Int.pow_dvd_pow_iff hn).mp this
  obtain ⟨c, rfl⟩ := hdvd
  refine h a b c ?_ ?_ ?_ hab ?_
  · rintro rfl
    exact hx (by ring)
  · rintro rfl
    exact hy (by ring)
  · rintro rfl
    exact hz (by ring)
  · exact mul_left_cancel₀ (pow_ne_zero n hg0) (by linear_combination heq)

/-! ## 3. The factorisation `x^(2k+1) + y^(2k+1) = (x + y) · S_k` -/

/-- `S_k(x, y) = x^(2k) − x^(2k−1) y + ⋯ + y^(2k)`, by `S_0 = 1`, `S_(k+1) = x² S_k + y^(2k+1) (y − x)`. -/
def oddSum (x y : ℤ) (k : ℕ) : ℤ :=
  Nat.rec (motive := fun _ => ℤ) 1 (fun k s => x ^ 2 * s + y ^ (2 * k + 1) * (y - x)) k

theorem oddSum_zero (x y : ℤ) : oddSum x y 0 = 1 := rfl

theorem oddSum_succ (x y : ℤ) (k : ℕ) :
    oddSum x y (k + 1) = x ^ 2 * oddSum x y k + y ^ (2 * k + 1) * (y - x) := rfl

theorem odd_pow_add_factor (x y : ℤ) (k : ℕ) : x ^ (2 * k + 1) + y ^ (2 * k + 1) = (x + y) * oddSum x y k := by
  induction k using Nat.rec with
  | zero =>
    show x ^ (2 * 0 + 1) + y ^ (2 * 0 + 1) = (x + y) * oddSum x y 0
    rw [oddSum_zero]
    ring
  | succ k ih =>
    show x ^ (2 * (k + 1) + 1) + y ^ (2 * (k + 1) + 1) = (x + y) * oddSum x y (k + 1)
    rw [oddSum_succ]
    linear_combination x ^ 2 * ih

/-- The odd numbers `1, 3, 5, …` in ℤ, counted: `oddCount k` is the exponent `2k + 1`. -/
def oddCount (k : ℕ) : ℤ := Nat.rec (motive := fun _ => ℤ) 1 (fun _ c => c + 2) k

/-- `S_k ≡ (2k+1) y^(2k)` modulo `x + y` (put `x = −y`). -/
theorem oddSum_mod (x y : ℤ) (k : ℕ) : ∃ T, oddSum x y k = oddCount k * y ^ (2 * k) + (x + y) * T := by
  induction k using Nat.rec with
  | zero =>
    refine ⟨0, ?_⟩
    show oddSum x y 0 = oddCount 0 * y ^ (2 * 0) + (x + y) * 0
    rw [oddSum_zero, show oddCount 0 = 1 from rfl]
    ring
  | succ k ih =>
    obtain ⟨T, hT⟩ := ih
    refine ⟨x ^ 2 * T + (x - y) * oddCount k * y ^ (2 * k) - y ^ (2 * k + 1), ?_⟩
    show oddSum x y (k + 1) = oddCount (k + 1) * y ^ (2 * (k + 1)) + (x + y) * _
    rw [oddSum_succ, show oddCount (k + 1) = oddCount k + 2 from rfl, hT]
    ring

/-- A common measure of `x + y` and `S_k` measures `(2k+1) y^(2k)`. -/
theorem common_dvd_factors {x y q : ℤ} (k : ℕ) (h1 : q ∣ x + y) (h2 : q ∣ oddSum x y k) :
    q ∣ oddCount k * y ^ (2 * k) := by
  obtain ⟨T, hT⟩ := oddSum_mod x y k
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  exact ⟨b - a * T, by linear_combination hb - hT - T * ha⟩

/-! ## 4. Remainders: the exponent 3 without 3, and the exponent 5 with the auxiliary prime 11 -/

/-- A number not measured by 3, as the period wrote it: `3s + 1` or `3s + 2`. (Division with remainder by 3 is
not on the era list: `omega` on `a % 3` leaves `Int.mul_ediv_self_le`, `Int.lt_mul_ediv_self_add`; see the journal.) -/
def NotMul3 (a : ℤ) : Prop := ∃ s, a = 3 * s + 1 ∨ a = 3 * s + 2

/-- A cube prime to 3 is `9t + 1` or `9t + 8`. -/
theorem cube_mod9 {a : ℤ} (h : NotMul3 a) : ∃ t, a ^ 3 = 9 * t + 1 ∨ a ^ 3 = 9 * t + 8 := by
  obtain ⟨s, rfl | rfl⟩ := h
  · exact ⟨3 * s ^ 3 + 3 * s ^ 2 + s, Or.inl (by ring)⟩
  · exact ⟨3 * s ^ 3 + 6 * s ^ 2 + 4 * s, Or.inr (by ring)⟩

theorem mod9_contra {X Y Z a b c : ℤ} (h : X + Y = Z) (ha : X = 9 * a + 1 ∨ X = 9 * a + 8)
    (hb : Y = 9 * b + 1 ∨ Y = 9 * b + 8) (hc : Z = 9 * c + 1 ∨ Z = 9 * c + 8) : False := by
  omega

/-- **The first case for 3**: if 3 measures none of `x, y, z`, then `x³ + y³ ≠ z³`. -/
theorem flt_three_case_one {x y z : ℤ} (hx : NotMul3 x) (hy : NotMul3 y) (hz : NotMul3 z) :
    x ^ 3 + y ^ 3 ≠ z ^ 3 := by
  intro h
  obtain ⟨a, ha⟩ := cube_mod9 hx
  obtain ⟨b, hb⟩ := cube_mod9 hy
  obtain ⟨c, hc⟩ := cube_mod9 hz
  exact mod9_contra h ha hb hc

theorem pow5_shift (s r : ℤ) :
    (11 * s + r) ^ 5 = 11 * (s * (5 * r ^ 4 + 110 * s * r ^ 3 + 1210 * s ^ 2 * r ^ 2 + 6655 * s ^ 3 * r
      + 14641 * s ^ 4)) + r ^ 5 := by
  ring

theorem small_fifth {r : ℤ} (h0 : 0 < r) (h1 : r < 11) : ∃ q, r ^ 5 = 11 * q + 1 ∨ r ^ 5 = 11 * q + 10 := by
  have hr : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 := by omega
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, Or.inl (by decide)⟩
  · exact ⟨2, Or.inr (by decide)⟩
  · exact ⟨22, Or.inl (by decide)⟩
  · exact ⟨93, Or.inl (by decide)⟩
  · exact ⟨284, Or.inl (by decide)⟩
  · exact ⟨706, Or.inr (by decide)⟩
  · exact ⟨1527, Or.inr (by decide)⟩
  · exact ⟨2978, Or.inr (by decide)⟩
  · exact ⟨5368, Or.inl (by decide)⟩
  · exact ⟨9090, Or.inr (by decide)⟩

/-- A number not measured by 11: `11s + r` with `0 < r < 11`. -/
def NotMul11 (a : ℤ) : Prop := ∃ s r, 0 < r ∧ r < 11 ∧ a = 11 * s + r

/-- A fifth power prime to 11 is `11t + 1` or `11t + 10`. -/
theorem fifth_mod11 {a : ℤ} (h : NotMul11 a) : ∃ t, a ^ 5 = 11 * t + 1 ∨ a ^ 5 = 11 * t + 10 := by
  obtain ⟨s, r, h0, h1, rfl⟩ := h
  obtain ⟨q, hq⟩ := small_fifth h0 h1
  rw [pow5_shift]
  rcases hq with hq | hq
  · exact ⟨s * (5 * r ^ 4 + 110 * s * r ^ 3 + 1210 * s ^ 2 * r ^ 2 + 6655 * s ^ 3 * r + 14641 * s ^ 4) + q,
      Or.inl (by rw [hq]; ring)⟩
  · exact ⟨s * (5 * r ^ 4 + 110 * s * r ^ 3 + 1210 * s ^ 2 * r ^ 2 + 6655 * s ^ 3 * r + 14641 * s ^ 4) + q,
      Or.inr (by rw [hq]; ring)⟩

theorem mod11_contra {X Y Z a b c : ℤ} (h : X + Y = Z) (ha : X = 11 * a + 1 ∨ X = 11 * a + 10)
    (hb : Y = 11 * b + 1 ∨ Y = 11 * b + 10) (hc : Z = 11 * c + 1 ∨ Z = 11 * c + 10) : False := by
  omega

/-- **Sophie Germain's auxiliary prime for 5**: if `x⁵ + y⁵ = z⁵`, then 11 measures one of `x, y, z`. -/
theorem flt_five_eleven {x y z : ℤ} (hx : NotMul11 x) (hy : NotMul11 y) (hz : NotMul11 z) :
    x ^ 5 + y ^ 5 ≠ z ^ 5 := by
  intro h
  obtain ⟨a, ha⟩ := fifth_mod11 hx
  obtain ⟨b, hb⟩ := fifth_mod11 hy
  obtain ⟨c, hc⟩ := fifth_mod11 hz
  exact mod11_contra h ha hb hc

end LeanBoard.FermatEra.Trial
