import LeanBoard.FermatEra.Library.Books

/-!
# Trial 1, target 3: the exponent 4 (Fermat, Observation XLV)

Fermat's descent: if `x⁴ + y⁴ = z²` in nonzero whole numbers, there is another solution with a smaller `|z|`.
Remove the common measure (Euclid VII.2); one of `x, y` is odd; `(x², y², z)` is a primitive right triangle, so
`x² = m² − n²`, `y² = 2mn`, `z = m² + n²`; then `(x, n, m)` is one too, `n = 2rs`, `m = r² + s²`; `y² = 4m·rs` with
`m`, `r`, `s` prime to one another, so `m`, `r`, `s` are squares up to sign: `m = d²`, `r² = u⁴`, `s² = v⁴`, and
`u⁴ + v⁴ = d²` with `|d| < |z|`. Then `x⁴ + y⁴ = z⁴` has no solution, since `(x, y, z²)` would be one.
-/

namespace LeanBoard.FermatEra.Trial

open LeanBoard.FermatEra.Library

/-! ## Numbers prime to one another, from `IsCoprime a b : ∃ u v, u a + v b = 1` -/

theorem cop_add_mul {x y : ℤ} (h : IsCoprime x y) (k : ℤ) : IsCoprime (x + y * k) y := by
  obtain ⟨u, v, huv⟩ := h
  exact ⟨u, v - u * k, by linear_combination huv⟩

theorem cop_neg_right {x y : ℤ} (h : IsCoprime x y) : IsCoprime x (-y) := by
  obtain ⟨u, v, huv⟩ := h
  exact ⟨u, -v, by linear_combination huv⟩

theorem gcd_of_cop {x y : ℤ} (h : IsCoprime x y) : Int.gcd x y = 1 := Int.isCoprime_iff_gcd_eq_one.mp h

theorem cop_of_gcd {x y : ℤ} (h : Int.gcd x y = 1) : IsCoprime x y := Int.isCoprime_iff_gcd_eq_one.mpr h

/-! Small facts for `omega`, each with only the hypotheses it needs (`omega` on a crowded context, or with `/`,
leaves names the era list refuses). -/

theorem not_two_add_two_eq_one {p q : ℤ} (h : 2 * p + 2 * q = 1) : False := by omega

theorem not_four_add_two {p q : ℤ} (h : 4 * p + 2 = 4 * q) : False := by omega

theorem not_four_add_one {p q : ℤ} (h : 4 * p + 1 = 4 * q) : False := by omega

theorem pos_of_odd_nonneg {m i : ℤ} (hi : m = 2 * i + 1) (h : 0 ≤ m) : 0 < m := by omega

/-- An odd number is `2k + 1` (the witness `a / 2`; only `Int.emod_def` is needed). -/
theorem odd_witness {a : ℤ} (h : a % 2 = 1) : ∃ k, a = 2 * k + 1 := ⟨a / 2, by omega⟩

theorem nat_lt_of_lt_of_le {a b c : ℕ} (h1 : a < b) (h2 : b ≤ c) : a < c := by omega

/-- Two numbers prime to one another are not both even. -/
theorem not_both_even {a b : ℤ} (h : IsCoprime a b) (ha : a % 2 = 0) (hb : b % 2 = 0) : False := by
  obtain ⟨u, v, huv⟩ := h
  obtain ⟨a', rfl⟩ := Int.dvd_of_emod_eq_zero ha
  obtain ⟨b', rfl⟩ := Int.dvd_of_emod_eq_zero hb
  exact not_two_add_two_eq_one (p := u * a') (q := v * b') (by linear_combination huv)

/-- The square of an odd number is odd. -/
theorem sq_odd {a : ℤ} (ha : a % 2 = 1) : a ^ 2 % 2 = 1 :=
  Int.odd_iff.mp ((Int.odd_iff.mpr ha).pow)

/-- If `a b = ± e²` with `a`, `b` prime to one another, then `a² = u⁴` for some `u`. -/
theorem sq_sq_of_mul {a b e : ℤ} (h : IsCoprime a b) (hab : a * b = e ^ 2 ∨ a * b = -e ^ 2) :
    ∃ u, a ^ 2 = u ^ 4 := by
  have key : ∀ c, Int.gcd a c = 1 → a * c = e ^ 2 → ∃ u, a ^ 2 = u ^ 4 := by
    intro c hc hac
    obtain ⟨u, hu | hu⟩ := coprime_mul_eq_sq hc hac
    · exact ⟨u, by rw [hu]; ring⟩
    · exact ⟨u, by rw [hu]; ring⟩
  rcases hab with hab | hab
  · exact key b (gcd_of_cop h) hab
  · exact key (-b) (gcd_of_cop (cop_neg_right h)) (by linear_combination -hab)

/-- `m ≥ 0` and `m = ± d²` give `m = d²`. -/
theorem eq_sq_of_nonneg {m d : ℤ} (hm : 0 ≤ m) (h : m = d ^ 2 ∨ m = -d ^ 2) : m = d ^ 2 := by
  rcases h with h | h
  · exact h
  · have := sq_nonneg d
    linarith

/-! ## The descent step -/

/-- The core step: `a` odd, `a`, `b` prime to one another, `a⁴ + b⁴ = z²`, `z > 0` give a solution with a smaller
square on the right. -/
theorem descent_step_odd {a b z : ℤ} (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hab : Int.gcd a b = 1) (ha : a % 2 = 1)
    (hz : 0 < z) (h : a ^ 4 + b ^ 4 = z ^ 2) :
    ∃ u v d, u ≠ 0 ∧ v ≠ 0 ∧ d ≠ 0 ∧ u ^ 4 + v ^ 4 = d ^ 2 ∧ d ^ 2 < z ^ 2 := by
  have h1 : (a ^ 2) ^ 2 + (b ^ 2) ^ 2 = z ^ 2 := by linear_combination h
  obtain ⟨m, n, hx, hy, hz', hmn, hpar, hm0⟩ :=
    right_triangle_from_two_numbers h1 (euclid_VII_27 2 2 hab) (sq_odd ha) hz
  -- `n ≠ 0`, since `b ≠ 0`
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact pow_ne_zero 2 hb0 (by rw [hy]; ring)
  -- `m` odd and `n` even: otherwise `a² + n² = m²` is `2 ≡ 0 (mod 4)`
  have hpar' : m % 2 = 1 ∧ n % 2 = 0 := by
    rcases hpar with ⟨hm2, hn2⟩ | hmn2
    · exfalso
      obtain ⟨k, rfl⟩ := odd_witness ha
      obtain ⟨i, rfl⟩ := Int.dvd_of_emod_eq_zero hm2
      obtain ⟨j, rfl⟩ := odd_witness hn2
      exact not_four_add_two (p := k ^ 2 + k + j ^ 2 + j) (q := i ^ 2) (by linear_combination hx)
    · exact hmn2
  have hm : 0 < m := by
    obtain ⟨i, hi⟩ := odd_witness hpar'.1
    exact pos_of_odd_nonneg hi hm0
  -- `(a, n, m)` is a primitive right triangle
  have h2 : a ^ 2 + n ^ 2 = m ^ 2 := by linear_combination hx
  have han : Int.gcd a n = 1 := by
    have c1 : IsCoprime n (m ^ 2) := (cop_of_gcd hmn).symm.pow_right
    rw [show m ^ 2 = a ^ 2 + n * n by linear_combination -h2] at c1
    have c2 : IsCoprime n (a * a) := by
      have := c1.of_add_mul_left_right
      rw [show a ^ 2 = a * a by ring] at this
      exact this
    exact gcd_of_cop c2.of_mul_right_left.symm
  obtain ⟨r, s, ha', hn', hm', hrs, -, -⟩ := right_triangle_from_two_numbers h2 han ha hm
  -- `b` is even, `b = 2w`, and `w² = m · rs`
  have hb2 : b % 2 = 0 := by
    rcases even_or_odd b with hb | hb
    · exact hb
    · exfalso
      obtain ⟨t, rfl⟩ := odd_witness hb
      rw [hn'] at hy
      exact not_four_add_one (p := t ^ 2 + t) (q := m * (r * s)) (by linear_combination hy)
  obtain ⟨w, rfl⟩ := Int.dvd_of_emod_eq_zero hb2
  have hw : w ^ 2 = m * (r * s) := by
    rw [hn'] at hy
    exact mul_left_cancel₀ (by decide : (4 : ℤ) ≠ 0) (by linear_combination hy)
  -- `m` is prime to `r s`
  have crs : IsCoprime r s := cop_of_gcd hrs
  have cmr : IsCoprime m r := by
    have := cop_add_mul (crs.symm.pow_left (m := 2)) r
    rw [show s ^ 2 + r * r = m by rw [hm']; ring] at this
    exact this
  have cms : IsCoprime m s := by
    have := cop_add_mul (crs.pow_left (m := 2)) s
    rw [show r ^ 2 + s * s = m by rw [hm']; ring] at this
    exact this
  have cm : IsCoprime m (r * s) := cmr.mul_right cms
  -- so `m = d²`, `r s = ± e²`, `r² = u⁴`, `s² = v⁴`
  obtain ⟨d, hd⟩ := coprime_mul_eq_sq (gcd_of_cop cm) hw.symm
  have hmd : m = d ^ 2 := eq_sq_of_nonneg (by omega) hd
  obtain ⟨e, he⟩ := coprime_mul_eq_sq (gcd_of_cop cm.symm) (by rw [hw]; ring)
  obtain ⟨u, hu⟩ := sq_sq_of_mul crs he
  obtain ⟨v, hv⟩ := sq_sq_of_mul crs.symm (e := e) (by
    rcases he with he | he
    · exact Or.inl (by linear_combination he)
    · exact Or.inr (by linear_combination he))
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact hn0 (by rw [hn']; ring)
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact hn0 (by rw [hn']; ring)
  refine ⟨u, v, d, ?_, ?_, ?_, ?_, ?_⟩
  · rintro rfl
    exact pow_ne_zero 2 hr0 (by rw [hu]; ring)
  · rintro rfl
    exact pow_ne_zero 2 hs0 (by rw [hv]; ring)
  · rintro rfl
    rw [hmd] at hm
    exact absurd hm (by decide)
  · rw [← hu, ← hv, ← hmd, hm']
  · have q1 := Int.le_self_sq m
    have q2 := Int.le_self_sq z
    have q3 : 0 < n ^ 2 := lt_of_le_of_ne' (sq_nonneg n) (pow_ne_zero 2 hn0)
    rw [← hmd]
    linarith

/-- Removing the common measure: a solution gives one with `x`, `y` prime to one another and `|z|` no larger. -/
theorem coprime_solution {x y z : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (h : x ^ 4 + y ^ 4 = z ^ 2) :
    ∃ a b c, a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ Int.gcd a b = 1 ∧ a ^ 4 + b ^ 4 = c ^ 2 ∧ c.natAbs ≤ z.natAbs := by
  obtain ⟨g, a, b, hg, rfl, rfl, hab⟩ := euclid_VII_2_reduce (b := y) hx
  have hg0 : g ≠ 0 := hg.ne'
  have hdvd : g ^ 2 ∣ z := by
    have : (g ^ 2) ^ 2 ∣ z ^ 2 := ⟨a ^ 4 + b ^ 4, by rw [← h]; ring⟩
    exact (Int.pow_dvd_pow_iff two_ne_zero).mp this
  obtain ⟨c, rfl⟩ := hdvd
  refine ⟨a, b, c, ?_, ?_, ?_, hab, ?_, ?_⟩
  · rintro rfl
    exact hx (by ring)
  · rintro rfl
    exact hy (by ring)
  · rintro rfl
    exact hz (by ring)
  · exact mul_left_cancel₀ (pow_ne_zero 4 hg0) (by linear_combination h)
  · rw [Int.natAbs_mul, mul_comm]
    exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr (pow_ne_zero 2 hg0))

/-- A solution with `c ≠ 0` has one with the same `c²` and `c > 0`. -/
theorem pos_root {c : ℤ} (hc : c ≠ 0) : ∃ z, 0 < z ∧ z ^ 2 = c ^ 2 := by
  rcases Int.lt_or_gt_of_ne hc with h | h
  · exact ⟨-c, by omega, by ring⟩
  · exact ⟨c, h, rfl⟩

/-- **Fermat (Observation XLV)**: `x⁴ + y⁴ = z²` has no solution in nonzero whole numbers. -/
theorem fourth_add_fourth_ne_sq : ∀ x y z : ℤ, x ≠ 0 → y ≠ 0 → z ≠ 0 → x ^ 4 + y ^ 4 ≠ z ^ 2 := by
  intro x y z hx hy hz h
  let P : ℕ → Prop := fun k =>
    ∃ x y z : ℤ, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ x ^ 4 + y ^ 4 = z ^ 2 ∧ z.natAbs = k
  refine descent P ?_ z.natAbs (Int.natAbs_pos.mpr hz) ⟨x, y, z, hx, hy, hz, h, rfl⟩
  rintro k - ⟨x, y, z, hx, hy, hz, h, rfl⟩
  obtain ⟨a, b, c, ha, hb, hc, hab, habc, hcz⟩ := coprime_solution hx hy hz h
  obtain ⟨c', hc'0, hc'⟩ := pos_root hc
  have hstep : ∃ u v d, u ≠ 0 ∧ v ≠ 0 ∧ d ≠ 0 ∧ u ^ 4 + v ^ 4 = d ^ 2 ∧ d ^ 2 < c' ^ 2 := by
    rcases even_or_odd a with ha2 | ha2
    · rcases even_or_odd b with hb2 | hb2
      · exact absurd (not_both_even (cop_of_gcd hab) ha2 hb2) id
      · exact descent_step_odd hb ha (by rw [Int.gcd_comm]; exact hab) hb2 hc'0
          (by rw [hc']; linear_combination habc)
    · exact descent_step_odd ha hb hab ha2 hc'0 (by rw [hc']; exact habc)
  obtain ⟨u, v, d, hu, hv, hd, huvd, hlt⟩ := hstep
  rw [hc'] at hlt
  have hlt' : d.natAbs < c.natAbs := Int.natAbs_lt_iff_sq_lt.mpr hlt
  refine ⟨d.natAbs, Int.natAbs_pos.mpr hd, ?_, u, v, d, hu, hv, hd, huvd, rfl⟩
  exact nat_lt_of_lt_of_le hlt' hcz

/-- **The exponent 4**: `x⁴ + y⁴ = z⁴` has no solution in nonzero whole numbers. -/
theorem flt_four : ∀ x y z : ℤ, x ≠ 0 → y ≠ 0 → z ≠ 0 → x ^ 4 + y ^ 4 ≠ z ^ 4 := by
  intro x y z hx hy hz h
  exact fourth_add_fourth_ne_sq x y (z ^ 2) hx hy (pow_ne_zero 2 hz) (by rw [h]; ring)

end LeanBoard.FermatEra.Trial
