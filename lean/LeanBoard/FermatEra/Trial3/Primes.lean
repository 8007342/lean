import LeanBoard.FermatEra.Trial3.Form

/-!
# Trial 3, target 1, part 2: an odd prime that measures `p² + 3q²` is itself `c² + 3d²`

By infinite descent alone, with neither Fermat's little theorem nor his claim of 1654 (so with no statement
that was added to the library for trial 3).

1. `reduce_form`: `p`, `q` are replaced by remainders of size below `ℓ/2`, then divided by their common
   measure. So the prime
   `ℓ` measures some `x² + 3y² = ℓM` with `x`, `y` prime to one another and `0 < M < ℓ`.
2. `no_cofactor`: if every odd prime measuring `M` is `c² + 3d²`, then so is `ℓ`: `M` goes down to 1, by
   dividing `x² + 3y²`
   by such a prime (`choose_sign`, `divide`), or by 4 when `M` is even (`even_step`).
3. So if `ℓ` is not `c² + 3d²`, some odd prime measuring `M`, smaller than `ℓ`, is not either: `odd_prime_divisor_form`.
-/

namespace LeanBoard.FermatEra.Trial3

open LeanBoard.FermatEra.Library LeanBoard.FermatEra.Trial2

/-- `n` is a square and the triple of a square. -/
def IsForm (n : ℤ) : Prop := ∃ c d : ℤ, n = c ^ 2 + 3 * d ^ 2

/-! ## Dividing by 4 -/

/-- If `x − y` is measured by 4, `x² + 3y²` divides by 4: `X = y + f`, `Y = −f`. -/
theorem four_step {x y f : ℤ} (hxy : IsCoprime x y) (h : x = y + 4 * f) :
    ∃ X Y, IsCoprime X Y ∧ x ^ 2 + 3 * y ^ 2 = 4 * (X ^ 2 + 3 * Y ^ 2) := by
  refine ⟨y + f, -f, cop_of_mul (c := 1) (d := 1) ?_, by rw [h]; ring⟩
  rw [show 1 * (y + f) - 3 * 1 * -f = x by rw [h]; ring, show 1 * -f + 1 * (y + f) = y by ring]
  exact hxy

/-- An even `x² + 3y²` with `x`, `y` prime to one another divides by 4. -/
theorem even_step {x y K : ℤ} (hxy : IsCoprime x y) (h : x ^ 2 + 3 * y ^ 2 = 2 * K) :
    ∃ X Y, IsCoprime X Y ∧ x ^ 2 + 3 * y ^ 2 = 4 * (X ^ 2 + 3 * Y ^ 2) := by
  rcases odd_or_even (x - y) with ⟨e, he⟩ | ⟨e, he⟩
  swap
  · exact (not_even_odd (X := K - y ^ 2 - x * y) (m := 2 * e ^ 2 + 2 * e)
      (by linear_combination (x - y + 2 * e + 1) * he - h)).elim
  rcases odd_or_even y with ⟨n, hn⟩ | ⟨n, hn⟩
  · exact (cop_contra (q := 2) (not_dvd_small (by omega) (by omega)) hxy
      ⟨e + n, by linear_combination he + hn⟩ ⟨n, hn⟩).elim
  rcases odd_or_even e with ⟨f, hf⟩ | ⟨f, hf⟩
  · exact four_step hxy (f := f) (by linear_combination he + 2 * hf)
  · obtain ⟨X, Y, hc, hX⟩ := four_step hxy.neg_right (f := n + f + 1)
      (by linear_combination he + 2 * hf + 2 * hn)
    exact ⟨X, Y, hc, by linear_combination hX⟩

/-! ## The cofactor goes down to 1 -/

/-- `ℓM` is `x² + 3y²` with `x`, `y` prime to one another, and every odd prime measuring `M` is `c² + 3d²`. -/
def Cofactor (l : ℤ) (M : ℕ) : Prop := (∀ m : ℕ, EPrime m → m ≠ 2 → m ∣ M → IsForm m) ∧
  ∃ x y : ℤ, IsCoprime x y ∧ x ^ 2 + 3 * y ^ 2 = l * M

theorem cofactor_step {l i : ℤ} (hl : l = 2 * i + 1) (hno : ¬ IsForm l) (M : ℕ) (hM : 0 < M) (hC : Cofactor l M) :
    ∃ M', 0 < M' ∧ M' < M ∧ Cofactor l M' := by
  obtain ⟨hf, x, y, hxy, h⟩ := hC
  by_cases h1 : M = 1
  · rw [h1] at h
    exact absurd ⟨x, y, by rw [h]; exact (show l = l * 1 by ring)⟩ hno
  obtain ⟨m, hm, M', hM'⟩ := euclid_VII_31_e h1
  have hz : (M : ℤ) = (m : ℤ) * (M' : ℤ) := by rw [hM']; rfl
  by_cases h2 : m = 2
  · rw [h2] at hM' hz
    have hz' : (M : ℤ) = 2 * (M' : ℤ) := hz
    obtain ⟨X, Y, hXY, hX⟩ := even_step hxy (K := l * M') (by linear_combination h + l * hz')
    have h4 : 2 * (X ^ 2 + 3 * Y ^ 2) = l * M' :=
      mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by omega) (by linear_combination h + l * hz' - hX)
    obtain ⟨n, hn | hn⟩ := half M'
    · have hn' : (M' : ℤ) = 2 * (n : ℤ) := by rw [hn]; rfl
      have hMn : M = 4 * n := by rw [hM', hn]; ring
      obtain ⟨p0, p1⟩ := factor_lt (by omega) hMn hM
      refine ⟨n, p0, p1, fun k hk hk2 hd => hf k hk hk2 ?_, X, Y, hXY, ?_⟩
      · obtain ⟨c, hc⟩ := hd
        exact ⟨4 * c, by rw [hMn, hc]; ring⟩
      · exact mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by omega) (by linear_combination h4 + l * hn')
    · have hn' : (M' : ℤ) = 2 * (n : ℤ) + 1 := by rw [hn]; rfl
      exact (not_even_odd (X := X ^ 2 + 3 * Y ^ 2) (m := 2 * i * n + i + n)
        (by rw [h4, hn', hl]; ring)).elim
  · obtain ⟨p0, p1⟩ := factor_lt hm.1 hM' hM
    obtain ⟨c, d, hc⟩ := hf m hm h2 ⟨M', hM'⟩
    have h' : x ^ 2 + 3 * y ^ 2 = m * (l * M') := by rw [h, hz]; ring
    have key : ∃ X Y, IsCoprime X Y ∧ X ^ 2 + 3 * Y ^ 2 = l * M' := by
      rcases choose_sign hm hc h' with hd | hd
      · obtain ⟨X, Y, hx, hy, hX⟩ := divide hm hc h' hd
        exact ⟨X, Y, cop_of_mul (c := c) (d := d) (by rw [← hx, ← hy]; exact hxy), hX⟩
      · obtain ⟨X, Y, hx, hy, hX⟩ := divide hm (d := -d) (by rw [hc]; ring) h'
          (by rw [show c * y - -d * x = c * y + d * x by ring]; exact hd)
        exact ⟨X, Y, cop_of_mul (c := c) (d := -d) (by rw [← hx, ← hy]; exact hxy), hX⟩
    refine ⟨M', p0, p1, fun k hk hk2 hd => hf k hk hk2 ?_, key⟩
    obtain ⟨c, hc⟩ := hd
    exact ⟨m * c, by rw [hM', hc]; ring⟩

theorem no_cofactor {l i : ℤ} (hl : l = 2 * i + 1) (hno : ¬ IsForm l) {M : ℕ} (hM : 0 < M) : ¬ Cofactor l M :=
  descent (Cofactor l) (cofactor_step hl hno) M hM

/-! ## Small remainders -/

/-- Division with a remainder between `−i` and `i`, for the divisor `2i + 1`; the square is at most `i²`. -/
theorem small_rem {i : ℤ} (hi : 0 ≤ i) (a : ℤ) : ∃ t r, a = (2 * i + 1) * t + r ∧ r ^ 2 ≤ i ^ 2 := by
  have sq : ∀ r : ℤ, -i ≤ r → r ≤ i → r ^ 2 ≤ i ^ 2 := by
    intro r h1 h2
    have h3 := mul_nonneg (show 0 ≤ i - r by omega) (show 0 ≤ i + r by omega)
    rw [show (i - r) * (i + r) = i ^ 2 - r ^ 2 by ring] at h3
    omega
  obtain ⟨t, r, ha, h0, h1⟩ := euclid_VII_1_division a (show 0 < 2 * i + 1 by omega)
  rcases (show r ≤ i ∨ i < r by omega) with h | h
  · exact ⟨t, r, ha, sq r (by omega) h⟩
  · exact ⟨t + 1, r - (2 * i + 1), by linear_combination ha, sq _ (by omega) (by omega)⟩

/-- Two numbers, not both zero, divided by their greatest common measure. -/
theorem reduce_pair {a b : ℤ} (h : a ≠ 0 ∨ b ≠ 0) : ∃ g x y, 0 < g ∧ a = g * x ∧ b = g * y ∧ IsCoprime x y := by
  rcases h with h | h
  · obtain ⟨g, x, y, h0, h1, h2, h3⟩ := euclid_VII_2_reduce (b := b) h
    exact ⟨g, x, y, h0, h1, h2, Int.isCoprime_iff_gcd_eq_one.mpr h3⟩
  · obtain ⟨g, y, x, h0, h1, h2, h3⟩ := euclid_VII_2_reduce (b := a) h
    exact ⟨g, x, y, h0, h2, h1, (Int.isCoprime_iff_gcd_eq_one.mpr h3).symm⟩

/-- An odd prime measuring `p² + 3q²` measures `x² + 3y² = ℓM` with `0 < M < ℓ`. -/
theorem reduce_form {l : ℕ} (hl : EPrime l) {i : ℤ} (hi : (l : ℤ) = 2 * i + 1) {p q : ℤ} (hpq : IsCoprime p q)
    (h : (l : ℤ) ∣ p ^ 2 + 3 * q ^ 2) :
    ∃ x y : ℤ, ∃ M : ℕ, IsCoprime x y ∧ x ^ 2 + 3 * y ^ 2 = l * M ∧ 0 < M ∧ (M : ℤ) < l := by
  have hl1 := cast_gt hl.1
  obtain ⟨t, r, hp, hr⟩ := small_rem (show 0 ≤ i by omega) p
  obtain ⟨t', r', hq, hr'⟩ := small_rem (show 0 ≤ i by omega) q
  rw [← hi] at hp hq
  have hnot : ¬ ((l : ℤ) ∣ r ∧ (l : ℤ) ∣ r') := by
    rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact cop_contra (eprime_not_one hl) hpq ⟨t + a, by linear_combination hp + ha⟩
      ⟨t' + b, by linear_combination hq + hb⟩
  have hne : r ≠ 0 ∨ r' ≠ 0 := by
    by_cases h0 : r = 0
    · by_cases h1 : r' = 0
      · exact absurd ⟨⟨0, by rw [h0]; ring⟩, ⟨0, by rw [h1]; ring⟩⟩ hnot
      · exact Or.inr h1
    · exact Or.inl h0
  obtain ⟨g, x, y, hg, hx, hy, hxy⟩ := reduce_pair hne
  have hgl : ¬ (l : ℤ) ∣ g := by
    rintro ⟨c, hc⟩
    exact hnot ⟨⟨c * x, by rw [hx, hc]; ring⟩, ⟨c * y, by rw [hy, hc]; ring⟩⟩
  have hS : (l : ℤ) ∣ g ^ 2 * (x ^ 2 + 3 * y ^ 2) := by
    obtain ⟨e, he⟩ := h
    refine ⟨e - l * t ^ 2 - 2 * t * r - 3 * l * t' ^ 2 - 6 * t' * r', ?_⟩
    rw [hp, hq] at he
    rw [show g ^ 2 * (x ^ 2 + 3 * y ^ 2) = (g * x) ^ 2 + 3 * (g * y) ^ 2 by ring, ← hx, ← hy]
    linear_combination he
  obtain ⟨μ, hμ⟩ : (l : ℤ) ∣ x ^ 2 + 3 * y ^ 2 := by
    rcases euclid_VII_30_e hl hS with h1 | h1
    · exact absurd (dvd_of_sq hl h1) hgl
    · exact h1
  have hpos := form_pos hxy
  have hsize : g ^ 2 * (x ^ 2 + 3 * y ^ 2) = r ^ 2 + 3 * r' ^ 2 := by rw [hx, hy]; ring
  have hg1 : 0 ≤ (g - 1) * (g + 1) * (x ^ 2 + 3 * y ^ 2) :=
    mul_nonneg (mul_nonneg (show 0 ≤ g - 1 by omega) (show 0 ≤ g + 1 by omega)) (show 0 ≤ x ^ 2 + 3 * y ^ 2 by omega)
  rw [show (g - 1) * (g + 1) * (x ^ 2 + 3 * y ^ 2) = g ^ 2 * (x ^ 2 + 3 * y ^ 2) - (x ^ 2 + 3 * y ^ 2) by ring,
    hsize] at hg1
  have hll : (l : ℤ) * l = 4 * i ^ 2 + 4 * i + 1 := by rw [hi]; ring
  have hμ0 : 0 < μ := by
    by_contra hn
    have h2 := mul_nonneg (show 0 ≤ (l : ℤ) by omega) (show 0 ≤ -μ by omega)
    rw [show (l : ℤ) * -μ = -(l * μ) by ring, ← hμ] at h2
    linarith
  have hμl : μ < l := by
    by_contra hn
    have h2 := mul_nonneg (show 0 ≤ (l : ℤ) by omega) (show 0 ≤ μ - l by omega)
    rw [show (l : ℤ) * (μ - l) = l * μ - l * l by ring, ← hμ, hll] at h2
    linarith
  obtain ⟨M, rfl, hM⟩ := to_nat hμ0
  exact ⟨x, y, M, hxy, hμ, hM, hμl⟩

/-! ## The descent on the prime -/

/-- An odd prime that measures some `p² + 3q²`, `p`, `q` prime to one another, but is not itself `c² + 3d²`. -/
def BadPrime (l : ℕ) : Prop := EPrime l ∧ l ≠ 2 ∧ ¬ IsForm l ∧
  ∃ p q : ℤ, IsCoprime p q ∧ (l : ℤ) ∣ p ^ 2 + 3 * q ^ 2

theorem badPrime_step (l : ℕ) (_ : 0 < l) (hB : BadPrime l) : ∃ m, 0 < m ∧ m < l ∧ BadPrime m := by
  obtain ⟨hl, h2, hno, p, q, hpq, hd⟩ := hB
  obtain ⟨k, hk⟩ := odd_of_eprime hl h2
  have hi : (l : ℤ) = 2 * (k : ℤ) + 1 := by rw [hk]; rfl
  obtain ⟨x, y, M, hxy, hM, hM0, hMl⟩ := reduce_form hl hi hpq hd
  by_contra hnone
  refine no_cofactor hi hno hM0 ⟨fun m hm hm2 hmM => ?_, x, y, hxy, hM⟩
  by_contra hf
  obtain ⟨c, hc⟩ := hmM
  have hcz : (M : ℤ) = (m : ℤ) * (c : ℤ) := by rw [hc]; rfl
  have hle : (m : ℤ) ≤ M := by
    by_contra hlt
    exact not_dvd_small (cast_pos' hM0) (int_lt_of_not_le hlt) ⟨c, hcz⟩
  exact hnone ⟨m, nat_pos_gt hm.1, nat_lt_of_int (int_le_lt hle hMl), hm, hm2, hf, x, y, hxy,
    ⟨l * c, by rw [hM, hcz]; ring⟩⟩

/-- **An odd prime measuring `p² + 3q²`, with `p`, `q` prime to one another, is `c² + 3d²`.** -/
theorem odd_prime_divisor_form {l : ℕ} (hl : EPrime l) (h2 : l ≠ 2) {p q : ℤ} (hpq : IsCoprime p q)
    (h : (l : ℤ) ∣ p ^ 2 + 3 * q ^ 2) : ∃ c d : ℤ, (l : ℤ) = c ^ 2 + 3 * d ^ 2 := by
  by_contra hno
  have hl0 : 0 < l := by
    obtain ⟨e, rfl⟩ := add_two_form hl.1
    exact Trial.nat_succ_pos (e + 1)
  exact descent BadPrime badPrime_step l hl0 ⟨hl, h2, hno, p, q, hpq, h⟩

end LeanBoard.FermatEra.Trial3
