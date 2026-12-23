import Mathlib

namespace FermatRightTriangle

theorem even_desc_odd_of_coprime {a b : ℤ} (h : IsCoprime a b) (hb : 2 ∣ b) : a % 2 = 1 := by
  rcases Int.emod_two_eq_zero_or_one a with ha | ha
  · exfalso
    have hu := h.isUnit_of_dvd' (Int.dvd_of_emod_eq_zero ha) hb
    rcases Int.isUnit_iff.mp hu with h2 | h2 <;> norm_num at h2
  · exact ha

theorem even_desc_cop_pm {a b c d : ℤ} (h : IsCoprime a b) (ha : a = c ∨ a = -c) (hb : b = d ∨ b = -d) :
    IsCoprime c d := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    simp_all [IsCoprime.neg_left_iff, IsCoprime.neg_right_iff]

theorem even_desc_split {a b w : ℤ} (h : IsCoprime a (2 * b)) (hw : a * b = w ^ 2) (hw0 : w ≠ 0) :
    ∃ u v : ℤ, u ≠ 0 ∧ v ≠ 0 ∧ a ^ 2 = v ^ 4 ∧ b ^ 2 = u ^ 4 ∧ IsCoprime (2 * u ^ 2) (v ^ 2) := by
  have hab : IsCoprime a b := h.of_mul_right_right
  have hw2 : w ^ 2 ≠ 0 := pow_ne_zero 2 hw0
  obtain ⟨v, hv⟩ := Int.sq_of_gcd_eq_one (Int.isCoprime_iff_gcd_eq_one.mp hab) hw
  obtain ⟨u, hu⟩ := Int.sq_of_gcd_eq_one (Int.isCoprime_iff_gcd_eq_one.mp hab.symm)
    (by rw [mul_comm]; exact hw)
  have ha0 : a ≠ 0 := by rintro rfl; apply hw2; rw [← hw]; ring
  have hb0 : b ≠ 0 := by rintro rfl; apply hw2; rw [← hw]; ring
  refine ⟨u, v, ?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl; rcases hu with hu | hu <;> simp at hu <;> exact hb0 hu
  · rintro rfl; rcases hv with hv | hv <;> simp at hv <;> exact ha0 hv
  · rcases hv with rfl | rfl <;> ring
  · rcases hu with rfl | rfl <;> ring
  · refine (even_desc_cop_pm h hv ?_).symm
    rcases hu with rfl | rfl
    · left; rfl
    · right; ring

theorem even_desc_last {X u v : ℤ} (hX : 0 < X) (hu : u ≠ 0) (hv : v ≠ 0)
    (hXe : X ^ 2 = 4 * u ^ 4 + v ^ 4) (hc : IsCoprime (2 * u ^ 2) (v ^ 2)) :
    ∃ r s t : ℤ, r ≠ 0 ∧ s ≠ 0 ∧ t ≠ 0 ∧ (r.natAbs : ℤ) < X ∧ r ^ 4 - s ^ 4 = t ^ 2 := by
  have ht : PythagoreanTriple (v ^ 2) (2 * u ^ 2) X := by
    unfold PythagoreanTriple; linear_combination -hXe
  have hodd : v ^ 2 % 2 = 1 := even_desc_odd_of_coprime hc.symm (dvd_mul_right 2 _)
  obtain ⟨p, q, h1, h2, h3, h4, -, h6⟩ :=
    ht.coprime_classification' (Int.isCoprime_iff_gcd_eq_one.mp hc.symm) hodd hX
  have hpq : p * q = u ^ 2 := by linarith
  have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu
  have hp0 : p ≠ 0 := by rintro rfl; apply hu2; rw [← hpq, zero_mul]
  have hq0 : q ≠ 0 := by rintro rfl; apply hu2; rw [← hpq, mul_zero]
  obtain ⟨r, hr⟩ := Int.sq_of_gcd_eq_one h4 hpq
  have hp : p = r ^ 2 := by
    rcases hr with hr | hr
    · exact hr
    · exfalso; apply hp0; nlinarith [sq_nonneg r]
  obtain ⟨s, hs⟩ := Int.sq_of_gcd_eq_one (by rw [Int.gcd_comm]; exact h4)
    (by rw [mul_comm]; exact hpq)
  refine ⟨r, s, v, ?_, ?_, hv, ?_, ?_⟩
  · rintro rfl; apply hp0; rw [hp]; ring
  · rintro rfl; rcases hs with hs | hs <;> simp at hs <;> exact hq0 hs
  · calc (r.natAbs : ℤ) ≤ r ^ 2 := Int.natAbs_le_self_sq r
      _ = p := hp.symm
      _ ≤ p ^ 2 := Int.le_self_sq p
      _ < p ^ 2 + q ^ 2 := lt_add_of_pos_right _ (sq_pos_of_ne_zero hq0)
      _ = X := h3.symm
  · rw [hp] at h1
    rcases hs with rfl | rfl <;> linear_combination -h1

/-- Descent when `y` is even: `x² = m² + n²` and `y² = 2mn` with `m`, `n` coprime, so one of them is `2u²` and the other
`v²`; then `x² = v⁴ + 4u⁴` is a primitive triple, `v² = p² - q²`, `u² = pq`, `p = r²`, `q = s²`, and `r⁴ - s⁴ = v²`
with `0 < |r| < |x|`. -/
theorem descent_even {x y z : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (hc : IsCoprime x y) (heven : Even y)
    (h : x ^ 4 - y ^ 4 = z ^ 2) :
    ∃ x' y' z' : ℤ, x' ≠ 0 ∧ y' ≠ 0 ∧ z' ≠ 0 ∧ x'.natAbs < x.natAbs ∧ x' ^ 4 - y' ^ 4 = z' ^ 2 := by
  obtain ⟨X, hXd⟩ : ∃ X : ℤ, X = x.natAbs := ⟨_, rfl⟩
  have hX : 0 < X := by have := Int.natAbs_pos.mpr hx; omega
  have hX2 : X ^ 2 = x ^ 2 := by rw [hXd]; exact Int.natAbs_sq x
  have hX4 : x ^ 4 = X ^ 4 := by
    have : X ^ 4 = (X ^ 2) ^ 2 := by ring
    rw [this, hX2]; ring
  have hcz : IsCoprime z (y ^ 2) := by
    have h1 : IsCoprime (x ^ 4) (y ^ 2) := hc.pow
    have h2 := h1.add_mul_right_left (-(y ^ 2))
    rw [show x ^ 4 + -(y ^ 2) * y ^ 2 = z * z by linear_combination h] at h2
    exact h2.of_mul_left_left
  have hy2 : (2 : ℤ) ∣ y ^ 2 := dvd_pow (even_iff_two_dvd.mp heven) two_ne_zero
  have hz2 : z % 2 = 1 := even_desc_odd_of_coprime hcz hy2
  have ht : PythagoreanTriple z (y ^ 2) (X ^ 2) := by
    unfold PythagoreanTriple; linear_combination -h + hX4
  obtain ⟨m, n, h1, h2, h3, h4, h5, h6⟩ :=
    ht.coprime_classification' (Int.isCoprime_iff_gcd_eq_one.mp hcz) hz2 (by positivity)
  obtain ⟨w, hw⟩ := heven
  have hw0 : w ≠ 0 := by omega
  have hmn : m * n = 2 * w ^ 2 := by
    rw [hw] at h2
    apply mul_left_cancel₀ (two_ne_zero : (2 : ℤ) ≠ 0)
    linear_combination -h2
  have hmnc : IsCoprime m n := Int.isCoprime_iff_gcd_eq_one.mpr h4
  have key : ∃ u v : ℤ, u ≠ 0 ∧ v ≠ 0 ∧ X ^ 2 = 4 * u ^ 4 + v ^ 4 ∧ IsCoprime (2 * u ^ 2) (v ^ 2) := by
    rcases h5 with ⟨hm, -⟩ | ⟨-, hn⟩
    · obtain ⟨m', hm'⟩ := Int.dvd_of_emod_eq_zero hm
      subst hm'
      have e : n * m' = w ^ 2 := by
        apply mul_left_cancel₀ (two_ne_zero : (2 : ℤ) ≠ 0)
        linear_combination hmn
      obtain ⟨u, v, hu, hv, ha, hb, hcp⟩ := even_desc_split hmnc.symm e hw0
      exact ⟨u, v, hu, hv, by linear_combination h3 + 4 * hb + ha, hcp⟩
    · obtain ⟨n', hn'⟩ := Int.dvd_of_emod_eq_zero hn
      subst hn'
      have e : m * n' = w ^ 2 := by
        apply mul_left_cancel₀ (two_ne_zero : (2 : ℤ) ≠ 0)
        linear_combination hmn
      obtain ⟨u, v, hu, hv, ha, hb, hcp⟩ := even_desc_split hmnc e hw0
      exact ⟨u, v, hu, hv, by linear_combination h3 + 4 * hb + ha, hcp⟩
  obtain ⟨u, v, hu, hv, hXe, hcp⟩ := key
  obtain ⟨r, s, t, hr, hs, ht, hlt, he⟩ := even_desc_last hX hu hv hXe hcp
  refine ⟨r, s, t, hr, hs, ht, ?_, he⟩
  omega

end FermatRightTriangle
