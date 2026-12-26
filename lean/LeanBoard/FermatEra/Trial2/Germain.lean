import LeanBoard.FermatEra.Trial.OddPrime

/-!
# Trial 2, target 1: Sophie Germain's theorem, first case

Sophie Germain (about 1823, letters to Gauss and Legendre): if `p` and `q = 2p + 1` are odd primes, `xᵖ + yᵖ = zᵖ`
has no solution with `p` measuring none of `x, y, z`. Her argument, as written here:

1. Reduce to `x`, `y` prime to one another (Euclid VII.2), and write the equation `xᵖ + yᵖ + wᵖ = 0` with `w = −z`;
   then `x, y, w` are prime to one another two by two.
2. (**Barlow–Abel**, `barlow`) `(y + w) · S(y, w) = (−x)ᵖ` with the two factors prime to one another (a common measure
   measures `p·wᵖ⁻¹`, and `p ∤ x`), so `y + w = Aᵖ` and `S(y, w) = αᵖ` (`coprime_mul_eq_pow_odd`). The same for the
   other two pairs: `w + x = Bᵖ`, `x + y = Cᵖ`.
3. Modulo `q`, a `p`-th power is `0` or `±1` (`PowRes q p`). Three of `±1` never add to a multiple of `q`, so `q`
   measures one of `x, y, w`, say `x`. Then `Bᵖ + Cᵖ − Aᵖ = 2x`, and as before `q` measures one of `A, B, C`; not `B`
   (it would measure `w` and `x`), not `C`; so `q ∣ A`, `w ≡ −y`, `y ≡ Cᵖ ≡ ±1`, and
   `αᵖ = S(y, w) ≡ p·w^(p−1) ≡ p`, so `p ≡ 0` or `±1` modulo `q`: impossible.

`germain_first_case` is the theorem with step 3's fact about `p`-th powers modulo `q` as a hypothesis (it is Fermat's
little theorem for `q`, which the library does not have); `powRes_seven` and `powRes_eleven` prove that fact for
`(p, q) = (3, 7)` and `(5, 11)` by remainders, so `germain_three` and `germain_five` are complete.
-/

namespace LeanBoard.FermatEra.Trial2

open LeanBoard.FermatEra.Library

/-- A `n`-th power modulo `q` is `0`, `1` or `−1`: `q` measures the number, or its power is `q·t ± 1`. -/
def PowRes (q : ℤ) (n : ℕ) : Prop := ∀ a : ℤ, q ∣ a ∨ ∃ t e, (e = 1 ∨ e = -1) ∧ a ^ n = q * t + e

/-- `(qs + r)ⁿ = q·t + rⁿ`. -/
theorem pow_shift (q s r : ℤ) (n : ℕ) : ∃ t, (q * s + r) ^ n = q * t + r ^ n := by
  induction n using Nat.rec with
  | zero => exact ⟨0, by show (q * s + r) ^ 0 = q * 0 + r ^ 0; ring⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t * (q * s + r) + r ^ n * s, ?_⟩
    show (q * s + r) ^ (n + 1) = q * (t * (q * s + r) + r ^ n * s) + r ^ (n + 1)
    linear_combination (q * s + r) * ht

/-- An odd power of `−c` is minus that power of `c`. -/
theorem odd_neg_pow (c : ℤ) (k : ℕ) : (-c) ^ (2 * k + 1) = -(c ^ (2 * k + 1)) := by
  induction k using Nat.rec with
  | zero => show (-c) ^ (2 * 0 + 1) = -(c ^ (2 * 0 + 1)); ring
  | succ k ih =>
    show (-c) ^ (2 * (k + 1) + 1) = -(c ^ (2 * (k + 1) + 1))
    have e1 : (-c) ^ (2 * (k + 1) + 1) = (-c) ^ (2 * k + 1) * ((-c) * (-c)) := by ring
    have e2 : c ^ (2 * (k + 1) + 1) = c ^ (2 * k + 1) * (c * c) := by ring
    rw [e1, e2, ih]
    ring

/-- Three numbers each `1` or `−1` add to a multiple of `q` only if `q` measures `1` or `3`. -/
theorem three_signs {q a b c t : ℤ} (h1 : ¬ q ∣ 1) (h3 : ¬ q ∣ 3) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (hc : c = 1 ∨ c = -1) (h : a + b + c = q * t) : False := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
  first
  | exact h3 ⟨t, by linear_combination h⟩
  | exact h3 ⟨-t, by linear_combination -h⟩
  | exact h1 ⟨t, by linear_combination h⟩
  | exact h1 ⟨-t, by linear_combination -h⟩

/-- Two numbers prime to one another have no common measure but a unit. -/
theorem cop_contra {q u v : ℤ} (h1 : ¬ q ∣ 1) (huv : IsCoprime u v) (hu : q ∣ u) (hv : q ∣ v) : False := by
  obtain ⟨m, n, hmn⟩ := huv
  obtain ⟨u', rfl⟩ := hu
  obtain ⟨v', rfl⟩ := hv
  exact h1 ⟨m * u' + n * v', by linear_combination -hmn⟩

/-- If `a, b` are prime to one another and `aⁿ⁺¹ + bⁿ⁺¹ + wⁿ⁺¹ = 0`, then `b, w` are prime to one another. -/
theorem cop_third {a b w : ℤ} (n : ℕ) (hab : IsCoprime a b) (h : a ^ (n + 1) + b ^ (n + 1) + w ^ (n + 1) = 0) :
    IsCoprime b w := by
  have h1 : IsCoprime (b ^ (n + 1)) (a ^ (n + 1)) := hab.symm.pow
  have h2 := (h1.add_mul_left_right 1).neg_right
  rw [show -(a ^ (n + 1) + b ^ (n + 1) * 1) = w ^ (n + 1) by linear_combination -h] at h2
  exact (IsCoprime.pow_iff (Trial.nat_succ_pos n) (Trial.nat_succ_pos n)).mp h2

/-- **Barlow–Abel**: if `aᵖ + bᵖ + cᵖ = 0` (`p = 2k + 1`), `a`, `b` prime to one another and `c` prime to `p`, then
`a + b` and `S(a, b) = (aᵖ + bᵖ)/(a + b)` are prime to one another, so both are `p`-th powers. -/
theorem barlow {a b c : ℤ} (k : ℕ) (hab : IsCoprime a b) (hc : IsCoprime c (Trial.oddCount k))
    (h : a ^ (2 * k + 1) + b ^ (2 * k + 1) + c ^ (2 * k + 1) = 0) :
    (∃ A, a + b = A ^ (2 * k + 1)) ∧ ∃ α, Trial.oddSum a b k = α ^ (2 * k + 1) := by
  have hf : (a + b) * Trial.oddSum a b k = (-c) ^ (2 * k + 1) := by
    rw [← Trial.odd_pow_add_factor, odd_neg_pow]
    linear_combination h
  have hab' : IsCoprime (a + b) b := by
    have h0 := hab.add_mul_right_left 1
    rw [show a + 1 * b = a + b by ring] at h0
    exact h0
  have hcp : IsCoprime ((a + b) * Trial.oddSum a b k) (Trial.oddCount k) := by
    have h2 := (hc.pow_left (m := 2 * k + 1)).neg_left
    rw [show -(c ^ (2 * k + 1)) = (a + b) * Trial.oddSum a b k by rw [hf, odd_neg_pow]] at h2
    exact h2
  have hP : IsCoprime (a + b) (Trial.oddCount k) := hcp.of_mul_left_left
  obtain ⟨T, hT⟩ := Trial.oddSum_mod a b k
  have hS : IsCoprime (a + b) (Trial.oddSum a b k) := by
    rw [hT]
    exact (hP.mul_right (hab'.pow_right (n := 2 * k))).add_mul_left_right T
  have hodd : Odd (2 * k + 1) := (show ∃ m : ℕ, 2 * k + 1 = 2 * m + 1 from ⟨k, rfl⟩)
  refine ⟨coprime_mul_eq_pow_odd (Int.isCoprime_iff_gcd_eq_one.mp hS) hodd hf, ?_⟩
  exact coprime_mul_eq_pow_odd (Int.isCoprime_iff_gcd_eq_one.mp hS.symm) hodd
    (show Trial.oddSum a b k * (a + b) = (-c) ^ (2 * k + 1) by rw [mul_comm]; exact hf)

/-- Step 3 when `q` measures `x`. -/
theorem germain_core {k : ℕ} {q : ℤ} (hres : PowRes q (2 * k + 1)) (h1 : ¬ q ∣ 1) (h3 : ¬ q ∣ 3)
    (hP0 : ¬ q ∣ Trial.oddCount k) (hP1 : ¬ q ∣ Trial.oddCount k - 1) (hP2 : ¬ q ∣ Trial.oddCount k + 1)
    {x y w : ℤ} (hxy : IsCoprime x y) (hyw : IsCoprime y w) (hwx : IsCoprime w x)
    (hx : IsCoprime x (Trial.oddCount k)) (hy : IsCoprime y (Trial.oddCount k))
    (hw : IsCoprime w (Trial.oddCount k))
    (h : x ^ (2 * k + 1) + y ^ (2 * k + 1) + w ^ (2 * k + 1) = 0) (hqx : q ∣ x) : False := by
  obtain ⟨⟨A, hA⟩, ⟨α, hα⟩⟩ := barlow k hyw hx (by linear_combination h)
  obtain ⟨⟨B, hB⟩, -⟩ := barlow k hwx hy (by linear_combination h)
  obtain ⟨⟨C, hC⟩, -⟩ := barlow k hxy hw h
  obtain ⟨c, hc⟩ := hqx
  have hB' : ¬ q ∣ B := by
    rintro ⟨b', rfl⟩
    exact cop_contra h1 hwx ⟨b' * (q * b') ^ (2 * k) - c, by linear_combination hB - hc⟩ ⟨c, hc⟩
  have hC' : ¬ q ∣ C := by
    rintro ⟨c', rfl⟩
    exact cop_contra h1 hxy ⟨c, hc⟩ ⟨c' * (q * c') ^ (2 * k) - c, by linear_combination hC - hc⟩
  rcases hres C with hC0 | ⟨tC, eC, sC, hCt⟩
  · exact hC' hC0
  have hA' : q ∣ A := by
    rcases hres A with hA0 | ⟨tA, eA, sA, hAt⟩
    · exact hA0
    · exfalso
      rcases hres B with hB0 | ⟨tB, eB, sB, hBt⟩
      · exact hB' hB0
      have sA' : -eA = 1 ∨ -eA = -1 := by
        rcases sA with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl (by ring)
      exact three_signs (t := 2 * c - tB - tC + tA) h1 h3 sB sC sA'
        (by linear_combination -hBt - hCt + hAt - hB - hC + hA + 2 * hc)
  obtain ⟨a', rfl⟩ := hA'
  have hw1 : w = q * (a' * (q * a') ^ (2 * k) - tC + c) + -eC := by
    linear_combination hA - hC - hCt + hc
  have hf2 : (-eC) * (-eC) = 1 := by
    rcases sC with rfl | rfl
    · ring
    · ring
  obtain ⟨v, hv⟩ := pow_shift q (q * (a' * (q * a') ^ (2 * k) - tC + c) ^ 2
    + 2 * (a' * (q * a') ^ (2 * k) - tC + c) * (-eC)) 1 k
  have hw2k : w ^ (2 * k) = q * v + 1 := by
    have e1 : w ^ (2 * k) = (w ^ 2) ^ k := by ring
    have e2 : w ^ 2 = q * (q * (a' * (q * a') ^ (2 * k) - tC + c) ^ 2
        + 2 * (a' * (q * a') ^ (2 * k) - tC + c) * (-eC)) + 1 := by
      rw [hw1]
      linear_combination hf2
    rw [e1, e2, hv]
    ring
  obtain ⟨T, hT⟩ := Trial.oddSum_mod y w k
  rcases hres α with ⟨d, rfl⟩ | ⟨tα, eα, sα, hαt⟩
  · exact hP0 ⟨d * (q * d) ^ (2 * k) - Trial.oddCount k * v - a' * (q * a') ^ (2 * k) * T,
      by linear_combination hα - hT - Trial.oddCount k * hw2k - T * hA⟩
  · rcases sα with rfl | rfl
    · exact hP1 ⟨tα - Trial.oddCount k * v - a' * (q * a') ^ (2 * k) * T,
        by linear_combination hα - hT - Trial.oddCount k * hw2k - T * hA + hαt⟩
    · exact hP2 ⟨tα - Trial.oddCount k * v - a' * (q * a') ^ (2 * k) * T,
        by linear_combination hα - hT - Trial.oddCount k * hw2k - T * hA + hαt⟩

/-- **Sophie Germain's theorem, first case**, for `p = 2k + 1`, given the auxiliary prime `q`'s property
`PowRes q p` and that `q` measures none of `1, 3, p, p − 1, p + 1`, and that a number not measured by `p` is prime
to `p` (true for a prime `p`, see `Abel.lean`). -/
theorem germain_first_case {k : ℕ} {q : ℤ} (hres : PowRes q (2 * k + 1)) (h1 : ¬ q ∣ 1) (h3 : ¬ q ∣ 3)
    (hP0 : ¬ q ∣ Trial.oddCount k) (hP1 : ¬ q ∣ Trial.oddCount k - 1) (hP2 : ¬ q ∣ Trial.oddCount k + 1)
    (hcopP : ∀ a : ℤ, ¬ Trial.oddCount k ∣ a → IsCoprime a (Trial.oddCount k))
    {x y z : ℤ} (hx : ¬ Trial.oddCount k ∣ x) (hy : ¬ Trial.oddCount k ∣ y) (hz : ¬ Trial.oddCount k ∣ z) :
    x ^ (2 * k + 1) + y ^ (2 * k + 1) ≠ z ^ (2 * k + 1) := by
  intro h
  have hx0 : x ≠ 0 := by
    intro e
    exact hx ⟨0, by rw [e]; ring⟩
  have hp0 : 2 * k + 1 ≠ 0 := (Trial.nat_succ_pos (2 * k)).ne'
  obtain ⟨g, a, b, hg, rfl, rfl, hab⟩ := euclid_VII_2_reduce (b := y) hx0
  have hgz : g ∣ z :=
    (Int.pow_dvd_pow_iff hp0).mp ⟨a ^ (2 * k + 1) + b ^ (2 * k + 1), by rw [← h]; ring⟩
  obtain ⟨c, rfl⟩ := hgz
  have hcan : a ^ (2 * k + 1) + b ^ (2 * k + 1) = c ^ (2 * k + 1) :=
    mul_left_cancel₀ (pow_ne_zero (2 * k + 1) hg.ne') (by linear_combination h)
  have heq : a ^ (2 * k + 1) + b ^ (2 * k + 1) + (-c) ^ (2 * k + 1) = 0 := by
    rw [odd_neg_pow]
    linear_combination hcan
  have ha : ¬ Trial.oddCount k ∣ a := by
    rintro ⟨d, hd⟩
    exact hx ⟨g * d, by rw [hd]; ring⟩
  have hb : ¬ Trial.oddCount k ∣ b := by
    rintro ⟨d, hd⟩
    exact hy ⟨g * d, by rw [hd]; ring⟩
  have hc : ¬ Trial.oddCount k ∣ -c := by
    rintro ⟨d, hd⟩
    exact hz ⟨-(g * d), by linear_combination (-g) * hd⟩
  have cab : IsCoprime a b := Int.isCoprime_iff_gcd_eq_one.mpr hab
  have cbc : IsCoprime b (-c) := cop_third (2 * k) cab heq
  have heq2 : b ^ (2 * k + 1) + (-c) ^ (2 * k + 1) + a ^ (2 * k + 1) = 0 := by linear_combination heq
  have heq3 : (-c) ^ (2 * k + 1) + a ^ (2 * k + 1) + b ^ (2 * k + 1) = 0 := by linear_combination heq
  have cca : IsCoprime (-c) a := cop_third (2 * k) cbc heq2
  rcases hres a with hqa | ⟨ta, ea, sa, hta⟩
  · exact germain_core hres h1 h3 hP0 hP1 hP2 cab cbc cca (hcopP a ha) (hcopP b hb) (hcopP (-c) hc) heq hqa
  rcases hres b with hqb | ⟨tb, eb, sb, htb⟩
  · exact germain_core hres h1 h3 hP0 hP1 hP2 cbc cca cab (hcopP b hb) (hcopP (-c) hc) (hcopP a ha) heq2 hqb
  rcases hres (-c) with hqc | ⟨tc, ec, sc, htc⟩
  · exact germain_core hres h1 h3 hP0 hP1 hP2 cca cab cbc (hcopP (-c) hc) (hcopP a ha) (hcopP b hb) heq3 hqc
  exact three_signs (t := -(ta + tb + tc)) h1 h3 sa sb sc (by linear_combination heq - hta - htb - htc)

/-! ## The auxiliary primes 7 and 11, by remainders (Euclid VII.1) -/

theorem powRes_seven : PowRes 7 3 := by
  intro a
  obtain ⟨s, r, rfl, h0, h1⟩ := euclid_VII_1_division a (show (0 : ℤ) < 7 by norm_num)
  obtain ⟨t, ht⟩ := pow_shift 7 s r 3
  have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 := by omega
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨s, by ring⟩
  · exact Or.inr ⟨t, 1, Or.inl rfl, by linear_combination ht⟩
  · exact Or.inr ⟨t + 1, 1, Or.inl rfl, by linear_combination ht⟩
  · exact Or.inr ⟨t + 4, -1, Or.inr rfl, by linear_combination ht⟩
  · exact Or.inr ⟨t + 9, 1, Or.inl rfl, by linear_combination ht⟩
  · exact Or.inr ⟨t + 18, -1, Or.inr rfl, by linear_combination ht⟩
  · exact Or.inr ⟨t + 31, -1, Or.inr rfl, by linear_combination ht⟩

theorem powRes_eleven : PowRes 11 5 := by
  intro a
  obtain ⟨s, r, rfl, h0, h1⟩ := euclid_VII_1_division a (show (0 : ℤ) < 11 by norm_num)
  obtain ⟨t, ht0⟩ := pow_shift 11 s r 5
  have ht : (11 * s + r) ^ 5 = 11 * t + r * r * r * r * r := by rw [ht0]; ring
  have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 := by
    omega
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨s, by ring⟩
  · exact Or.inr ⟨t, 1, Or.inl rfl, by linear_combination ht⟩
  · exact Or.inr ⟨t + 3, -1, Or.inr rfl, by linear_combination ht⟩
  · exact Or.inr ⟨t + 22, 1, Or.inl rfl, by linear_combination ht⟩
  · exact Or.inr ⟨t + 93, 1, Or.inl rfl, by linear_combination ht⟩
  · exact Or.inr ⟨t + 284, 1, Or.inl rfl, by linear_combination ht⟩
  · exact Or.inr ⟨t + 707, -1, Or.inr rfl, by linear_combination ht⟩
  · exact Or.inr ⟨t + 1528, -1, Or.inr rfl, by linear_combination ht⟩
  · exact Or.inr ⟨t + 2979, -1, Or.inr rfl, by linear_combination ht⟩
  · exact Or.inr ⟨t + 5368, 1, Or.inl rfl, by linear_combination ht⟩
  · exact Or.inr ⟨t + 9091, -1, Or.inr rfl, by linear_combination ht⟩

/-- A number not measured by 3 is prime to 3. -/
theorem cop_three (a : ℤ) (h : ¬ (3 : ℤ) ∣ a) : IsCoprime a 3 := by
  obtain ⟨s, r, rfl, h0, h1⟩ := euclid_VII_1_division a (show (0 : ℤ) < 3 by norm_num)
  have hr : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hr with rfl | rfl | rfl
  · exact absurd ⟨s, by ring⟩ h
  · exact ⟨1, -s, by ring⟩
  · exact ⟨2, -(2 * s + 1), by ring⟩

/-- A number not measured by 5 is prime to 5. -/
theorem cop_five (a : ℤ) (h : ¬ (5 : ℤ) ∣ a) : IsCoprime a 5 := by
  obtain ⟨s, r, rfl, h0, h1⟩ := euclid_VII_1_division a (show (0 : ℤ) < 5 by norm_num)
  have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact absurd ⟨s, by ring⟩ h
  · exact ⟨1, -s, by ring⟩
  · exact ⟨3, -(3 * s + 1), by ring⟩
  · exact ⟨2, -(2 * s + 1), by ring⟩
  · exact ⟨-1, s + 1, by ring⟩

/-- **Sophie Germain for `p = 3`** (`q = 7`): if 3 measures none of `x, y, z`, then `x³ + y³ ≠ z³`. -/
theorem germain_three {x y z : ℤ} (hx : ¬ (3 : ℤ) ∣ x) (hy : ¬ (3 : ℤ) ∣ y) (hz : ¬ (3 : ℤ) ∣ z) :
    x ^ 3 + y ^ 3 ≠ z ^ 3 :=
  germain_first_case (k := 1) (q := 7) powRes_seven
    (by rintro ⟨c, hc⟩; omega) (by rintro ⟨c, hc⟩; omega)
    (by show ¬ (7 : ℤ) ∣ 3; rintro ⟨c, hc⟩; omega)
    (by show ¬ (7 : ℤ) ∣ 3 - 1; rintro ⟨c, hc⟩; omega)
    (by show ¬ (7 : ℤ) ∣ 3 + 1; rintro ⟨c, hc⟩; omega)
    cop_three hx hy hz

/-- **Sophie Germain for `p = 5`** (`q = 11`): if 5 measures none of `x, y, z`, then `x⁵ + y⁵ ≠ z⁵`. -/
theorem germain_five {x y z : ℤ} (hx : ¬ (5 : ℤ) ∣ x) (hy : ¬ (5 : ℤ) ∣ y) (hz : ¬ (5 : ℤ) ∣ z) :
    x ^ 5 + y ^ 5 ≠ z ^ 5 :=
  germain_first_case (k := 2) (q := 11) powRes_eleven
    (by rintro ⟨c, hc⟩; omega) (by rintro ⟨c, hc⟩; omega)
    (by show ¬ (11 : ℤ) ∣ 5; rintro ⟨c, hc⟩; omega)
    (by show ¬ (11 : ℤ) ∣ 5 - 1; rintro ⟨c, hc⟩; omega)
    (by show ¬ (11 : ℤ) ∣ 5 + 1; rintro ⟨c, hc⟩; omega)
    cop_five hx hy hz

end LeanBoard.FermatEra.Trial2
