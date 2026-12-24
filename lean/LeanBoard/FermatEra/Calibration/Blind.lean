import LeanBoard.FermatEra.Library.Books

/-!
# Fermat's right-triangle theorem from the era library (blind calibration)

`x⁴ - y⁴ = z²` has no solution in nonzero integers (Fermat, Observation XLV), by infinite descent on `|x|`.
-/

open LeanBoard.FermatEra.Library

namespace LeanBoard.FermatEra.Calibration.Blind

/-- With `x` odd and `y` even, a square `z² = x⁴ - y⁴` is odd. -/
lemma odd_leg {x y z : ℤ} (hx : x % 2 = 1) (hy : y % 2 = 0) (h : x ^ 4 - y ^ 4 = z ^ 2) : z % 2 = 1 := by
  rcases even_or_odd z with hz | hz
  · exfalso
    have hx4 : x ^ 4 % 2 = 1 := Int.odd_iff.mp ((Int.odd_iff.mpr hx).pow)
    obtain ⟨b, hb⟩ : ∃ b, y = 2 * b := ⟨y / 2, by omega⟩
    obtain ⟨c, hc⟩ : ∃ c, z = 2 * c := ⟨z / 2, by omega⟩
    have e : x ^ 4 = 2 * (b * y ^ 3 + c * z) := by linear_combination h + y ^ 3 * hb + z * hc
    generalize x ^ 4 = X at hx4 e
    generalize b * y ^ 3 + c * z = T at e
    omega
  · exact hz

/-- The second triangle of the even case: `m² + n² = x²`, `m` odd, `n = 2k`, `w² = m k` give a smaller solution. -/
lemma caseB_core {x m n k w : ℤ} (hx : 0 < x) (hm : 0 < m) (hn : 0 < n) (hmo : m % 2 = 1) (hk : n = 2 * k)
    (hc : Int.gcd m n = 1) (h : m ^ 2 + n ^ 2 = x ^ 2) (hw : w ^ 2 = m * k) :
    ∃ x' y' z' : ℤ, x' ≠ 0 ∧ y' ≠ 0 ∧ z' ≠ 0 ∧ x' ^ 4 - y' ^ 4 = z' ^ 2 ∧ x' ^ 2 < x ^ 2 := by
  have hco : IsCoprime m n := Int.isCoprime_iff_gcd_eq_one.mpr hc
  have hmk : IsCoprime m k := by
    rw [hk] at hco
    exact hco.of_mul_right_right
  obtain ⟨d, hd⟩ := coprime_mul_eq_sq (Int.isCoprime_iff_gcd_eq_one.mp hmk) hw.symm
  have hmd : m = d ^ 2 := by
    rcases hd with hd | hd
    · exact hd
    · linarith [sq_nonneg d]
  have hkpos : 0 < k := by omega
  obtain ⟨e, he⟩ := coprime_mul_eq_sq (Int.isCoprime_iff_gcd_eq_one.mp hmk.symm)
    (by linear_combination -hw : k * m = w ^ 2)
  have hke : k = e ^ 2 := by
    rcases he with he | he
    · exact he
    · linarith [sq_nonneg e]
  obtain ⟨a, b, hma, hnb, hxab, hab, -, ha0⟩ := right_triangle_from_two_numbers h hc hmo hx
  have habe : a * b = e ^ 2 := by linarith
  have hcab : IsCoprime a b := Int.isCoprime_iff_gcd_eq_one.mpr hab
  obtain ⟨c, hc'⟩ := coprime_mul_eq_sq hab habe
  have hac : a = c ^ 2 := by
    rcases hc' with hc' | hc'
    · exact hc'
    · linarith [sq_nonneg c]
  obtain ⟨f, hf⟩ := coprime_mul_eq_sq (Int.isCoprime_iff_gcd_eq_one.mp hcab.symm)
    (by linear_combination habe : b * a = e ^ 2)
  have hbf : b ^ 2 = (f ^ 2) ^ 2 := by
    rcases hf with hf | hf <;> rw [hf] <;> ring
  have hf0 : f ≠ 0 := by
    rintro rfl
    rcases hf with hf | hf <;> (rw [hf] at hnb; linarith)
  refine ⟨c, f, d, ?_, hf0, ?_, ?_, ?_⟩
  · rintro rfl
    rw [hac] at hma
    linarith [sq_nonneg b]
  · rintro rfl
    linarith
  · rw [hac] at hma
    linear_combination hmd - hma + hbf
  · have h1 := pow_pos (sq_pos_of_ne_zero hf0) 2
    have h2 := Int.le_self_sq (c ^ 2)
    have h3 := Int.le_self_sq x
    rw [hac] at hxab
    linarith

/-- One step of the descent, for `x > 0` and `x`, `y` prime to one another. -/
lemma core {x y z : ℤ} (hx : 0 < x) (hy : y ≠ 0) (hz : z ≠ 0) (hc : Int.gcd x y = 1)
    (h : x ^ 4 - y ^ 4 = z ^ 2) :
    ∃ x' y' z' : ℤ, x' ≠ 0 ∧ y' ≠ 0 ∧ z' ≠ 0 ∧ x' ^ 4 - y' ^ 4 = z' ^ 2 ∧ x' ^ 2 < x ^ 2 := by
  have hco : IsCoprime x y := Int.isCoprime_iff_gcd_eq_one.mpr hc
  have h4 : IsCoprime (y ^ 4) (z ^ 2) := by
    have h0 : IsCoprime (y ^ 4) (x ^ 4) := hco.symm.pow
    have e : x ^ 4 = z ^ 2 + y ^ 4 * 1 := by linear_combination h
    rw [e] at h0
    exact IsCoprime.add_mul_left_right_iff.mp h0
  have h2 : IsCoprime (y ^ 2) z := by
    have h0 : IsCoprime (y ^ 2 * y ^ 2) (z * z) := by
      have e1 : y ^ 2 * y ^ 2 = y ^ 4 := by ring
      have e2 : z * z = z ^ 2 := by ring
      rw [e1, e2]
      exact h4
    exact h0.of_mul_left_left.of_mul_right_left
  rcases even_or_odd y with hye | hyo
  · have hxo : x % 2 = 1 := by
      rcases even_or_odd x with hxe | hxo
      · exfalso
        have hu := hco.isUnit_of_dvd' (Int.dvd_of_emod_eq_zero hxe) (Int.dvd_of_emod_eq_zero hye)
        rcases Int.isUnit_iff.mp hu with h1 | h1 <;> omega
      · exact hxo
    have hzo : z % 2 = 1 := odd_leg hxo hye h
    have htri : z ^ 2 + (y ^ 2) ^ 2 = (x ^ 2) ^ 2 := by linear_combination -h
    obtain ⟨m, n, -, hyn, hxmn, hmn, hpar, hm0⟩ :=
      right_triangle_from_two_numbers htri (Int.isCoprime_iff_gcd_eq_one.mp h2.symm) hzo (pow_pos hx 2)
    obtain ⟨w, hw⟩ : ∃ w, y = 2 * w := ⟨y / 2, by omega⟩
    have hw0 : w ≠ 0 := by
      rintro rfl
      apply hy
      rw [hw]
      ring
    have hmnw : m * n = 2 * w ^ 2 := by
      rw [hw] at hyn
      linarith
    have hwpos : 0 < w ^ 2 := sq_pos_of_ne_zero hw0
    have hmpos : 0 < m := by
      by_contra hm
      have hm' : m = 0 := by omega
      rw [hm'] at hmnw
      linarith
    have hnpos : 0 < n := by
      have hn0 : n ≠ 0 := by
        rintro rfl
        linarith
      rcases Int.lt_or_gt_of_ne hn0 with hn | hn
      · have := Mathlib.Tactic.Linarith.mul_neg hn hmpos
        linarith
      · exact hn
    rcases hpar with ⟨hme, hno⟩ | ⟨hmo, hne⟩
    · obtain ⟨k, hk⟩ : ∃ k, m = 2 * k := ⟨m / 2, by omega⟩
      have hnm : Int.gcd n m = 1 := by
        rw [Int.gcd_comm]
        exact hmn
      exact caseB_core (w := w) hx hnpos hmpos hno hk hnm (by linear_combination -hxmn) (by rw [hk] at hmnw; linarith)
    · obtain ⟨k, hk⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
      exact caseB_core (w := w) hx hmpos hnpos hmo hk hmn (by linear_combination -hxmn) (by rw [hk] at hmnw; linarith)
  · have hy2 : y ^ 2 % 2 = 1 := Int.odd_iff.mp ((Int.odd_iff.mpr hyo).pow)
    have htri : (y ^ 2) ^ 2 + z ^ 2 = (x ^ 2) ^ 2 := by linear_combination -h
    obtain ⟨m, n, hym, hzn, hxmn, -, -, -⟩ :=
      right_triangle_from_two_numbers htri (Int.isCoprime_iff_gcd_eq_one.mp h2) hy2 (pow_pos hx 2)
    have hm0 : m ≠ 0 := by
      rintro rfl
      apply hz
      rw [hzn]
      ring
    have hn0 : n ≠ 0 := by
      rintro rfl
      apply hz
      rw [hzn]
      ring
    refine ⟨m, n, x * y, hm0, hn0, mul_ne_zero hx.ne' hy, ?_, ?_⟩
    · linear_combination -(x ^ 2 * hym + (m ^ 2 - n ^ 2) * hxmn)
    · linarith [sq_pos_of_ne_zero hn0]

/-- Dividing a solution by the greatest common measure of `x` and `y` (Euclid VII.2). -/
lemma reduce {x y z : ℤ} (hx : 0 < x) (hy : y ≠ 0) (hz : z ≠ 0) (h : x ^ 4 - y ^ 4 = z ^ 2) :
    ∃ x' y' z' : ℤ, 0 < x' ∧ y' ≠ 0 ∧ z' ≠ 0 ∧ Int.gcd x' y' = 1 ∧ x' ^ 4 - y' ^ 4 = z' ^ 2 ∧
      x'.natAbs ≤ x.natAbs := by
  obtain ⟨g, a, b, hg, hab, hxa, hyb⟩ := euclid_VII_2_measure (b := y) hx.ne'
  have hg' : (0 : ℤ) < g := by omega
  have hle : a.natAbs ≤ x.natAbs := by
    rw [hxa, Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.le_mul_of_pos_right _ hg
  generalize (g : ℤ) = G at hg' hxa hyb
  have hdvd : G ^ 2 ∣ z := by
    have h0 : (G ^ 2) ^ 2 ∣ z ^ 2 := ⟨a ^ 4 - b ^ 4, by rw [← h, hxa, hyb]; ring⟩
    exact (Int.pow_dvd_pow_iff two_ne_zero).mp h0
  obtain ⟨c, hc⟩ := hdvd
  have hg4 : G ^ 4 ≠ 0 := pow_ne_zero 4 hg'.ne'
  have hc' : a ^ 4 - b ^ 4 = c ^ 2 := by
    apply mul_left_cancel₀ hg4
    rw [hxa, hyb, hc] at h
    linear_combination h
  refine ⟨a, b, c, ?_, ?_, ?_, hab, hc', hle⟩
  · have ha0 : a ≠ 0 := by
      rintro rfl
      rw [hxa] at hx
      linarith
    rcases Int.lt_or_gt_of_ne ha0 with ha | ha
    · have := Mathlib.Tactic.Linarith.mul_neg ha hg'
      rw [hxa] at hx
      linarith
    · exact ha
  · rintro rfl
    apply hy
    rw [hyb]
    ring
  · rintro rfl
    apply hz
    rw [hc]
    ring

/-- A solution with `x > 0` gives one with a smaller `x²`. -/
lemma step_pos {x y z : ℤ} (hx : 0 < x) (hy : y ≠ 0) (hz : z ≠ 0) (h : x ^ 4 - y ^ 4 = z ^ 2) :
    ∃ x', x' ≠ 0 ∧ x' ^ 2 < x ^ 2 ∧ ∃ y' z' : ℤ, y' ≠ 0 ∧ z' ≠ 0 ∧ x' ^ 4 - y' ^ 4 = z' ^ 2 := by
  obtain ⟨a, b, c, ha, hb, hc, hab, habc, hle⟩ := reduce hx hy hz h
  obtain ⟨x', y', z', hx', hy', hz', h', hlt⟩ := core ha hb hc hab habc
  have h1 := Int.natAbs_lt_iff_sq_lt.mpr hlt
  exact ⟨x', hx', Int.natAbs_lt_iff_sq_lt.mp (by omega), y', z', hy', hz', h'⟩

/-- The property descended on: some solution has `|x| = n`. -/
def P (n : ℕ) : Prop := ∃ x y z : ℤ, x.natAbs = n ∧ y ≠ 0 ∧ z ≠ 0 ∧ x ^ 4 - y ^ 4 = z ^ 2

theorem not_fourth_sub_fourth_eq_sq {x y z : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    x ^ 4 - y ^ 4 ≠ z ^ 2 := by
  intro h
  refine descent P ?_ x.natAbs (Int.natAbs_pos.mpr hx) ⟨x, y, z, rfl, hy, hz, h⟩
  rintro n hn ⟨x, y, z, rfl, hy, hz, h⟩
  have hx0 : x ≠ 0 := Int.natAbs_pos.mp hn
  obtain ⟨x', hx', hlt, y', z', hy', hz', h'⟩ :
      ∃ x', x' ≠ 0 ∧ x' ^ 2 < x ^ 2 ∧ ∃ y' z' : ℤ, y' ≠ 0 ∧ z' ≠ 0 ∧ x' ^ 4 - y' ^ 4 = z' ^ 2 := by
    rcases Int.lt_or_gt_of_ne hx0 with hneg | hpos
    · obtain ⟨x', hx', hlt, rest⟩ := step_pos (x := -x) (by linarith) hy hz (by linear_combination h)
      have e : (-x) ^ 2 = x ^ 2 := by ring
      exact ⟨x', hx', by linarith, rest⟩
    · exact step_pos hpos hy hz h
  exact ⟨x'.natAbs, Int.natAbs_pos.mpr hx', Int.natAbs_lt_iff_sq_lt.mpr hlt, x', y', z', rfl, hy', hz', h'⟩

end LeanBoard.FermatEra.Calibration.Blind
