import LeanBoard.FermatEra.Trial3.Primes
import LeanBoard.FermatEra.Trial2.ThreeDescent

/-!
# Trial 3, target 1, part 3: Euler's cube lemma, and the exponent 3 with nothing assumed

`eulerCube : EulerCube`, by descent on `s` in `p² + 3q² = s³`. If `s = 1` then `p = ±1`, `q = 0`. Otherwise a prime `ℓ`
measures `s = ℓT`; it is `c² + 3d²` (`odd_prime_divisor_form`), and `p² + 3q² = ℓ·ℓ·ℓ·T³` divides by it three times,
each time with the same sign (`divide`, `divide_again`), leaving `P² + 3Q² = T³`. If `P`, `Q` had the cube form
with `a`, `b`, then `p`, `q`
would have it with `ca − 3db`, `cb + da`. So `T < s` is a smaller exception.
-/

namespace LeanBoard.FermatEra.Trial3

open LeanBoard.FermatEra.Library LeanBoard.FermatEra.Trial2

/-- The cube form: `p = a³ − 9ab²`, `q = 3a²b − 3b³`. -/
def CubeForm (p q : ℤ) : Prop := ∃ a b, p = a ^ 3 - 9 * a * b ^ 2 ∧ q = 3 * a ^ 2 * b - 3 * b ^ 3

/-- An exception to Euler's lemma with cube root `N`. -/
def Exception (N : ℕ) : Prop := ∃ p q m : ℤ, IsCoprime p q ∧ (N : ℤ) = 2 * m + 1 ∧
  p ^ 2 + 3 * q ^ 2 = (N : ℤ) ^ 3 ∧ ¬ CubeForm p q

/-- The product of `c, d` and a cube form three times over. -/
theorem cubeForm_mul {c d P Q : ℤ} (h : CubeForm P Q) {P1 Q1 P2 Q2 p q : ℤ} (h2 : P2 = c * P - 3 * d * Q)
    (h2' : Q2 = c * Q + d * P) (h1 : P1 = c * P2 - 3 * d * Q2) (h1' : Q1 = c * Q2 + d * P2)
    (h0 : p = c * P1 - 3 * d * Q1) (h0' : q = c * Q1 + d * P1) : CubeForm p q := by
  obtain ⟨a, b, rfl, rfl⟩ := h
  refine ⟨c * a - 3 * d * b, c * b + d * a, ?_, ?_⟩
  · rw [h0, h1, h1', h2, h2']; ring
  · rw [h0', h1, h1', h2, h2']; ring

/-- `p² + 3q² = 1` only for `p = ±1`, `q = 0`. -/
theorem cubeForm_one {p q : ℤ} (h : p ^ 2 + 3 * q ^ 2 = 1) : CubeForm p q := by
  have hq : q = 0 := by
    by_contra hq
    have h1 := sq_pos_of_ne_zero hq
    have h2 := sq_nonneg p
    omega
  rw [hq] at h ⊢
  exact ⟨p, 0, by linear_combination -p * h, by ring⟩

/-- Dividing three times by a prime `ℓ = c² + 3d²` of the right sign. -/
theorem three_divisions {l : ℕ} (hl : EPrime l) {c d p q T : ℤ} (hc : (l : ℤ) = c ^ 2 + 3 * d ^ 2)
    (hpq : IsCoprime p q) (h : p ^ 2 + 3 * q ^ 2 = l * (l * (l * T ^ 3))) (hd : (l : ℤ) ∣ c * q - d * p) :
    ∃ P Q, IsCoprime P Q ∧ P ^ 2 + 3 * Q ^ 2 = T ^ 3 ∧ (CubeForm P Q → CubeForm p q) := by
  obtain ⟨P1, Q1, hp, hq, h1⟩ := divide hl hc h hd
  obtain ⟨P2, Q2, hP1, hQ1, h2⟩ := divide_again hl hc hpq hp hq h1
  have c1 : IsCoprime P1 Q1 := cop_of_mul (c := c) (d := d) (by rw [← hp, ← hq]; exact hpq)
  obtain ⟨P, Q, hP2, hQ2, h3⟩ := divide_again hl hc c1 hP1 hQ1 h2
  have c2 : IsCoprime P2 Q2 := cop_of_mul (c := c) (d := d) (by rw [← hP1, ← hQ1]; exact c1)
  exact ⟨P, Q, cop_of_mul (c := c) (d := d) (by rw [← hP2, ← hQ2]; exact c2), h3,
    fun hf => cubeForm_mul hf hP2 hQ2 hP1 hQ1 hp hq⟩

/-- An exception gives a smaller one. -/
theorem exception_step (N : ℕ) (hN : 0 < N) (hE : Exception N) : ∃ T, 0 < T ∧ T < N ∧ Exception T := by
  obtain ⟨p, q, m, hpq, hm, h, hno⟩ := hE
  by_cases h1 : N = 1
  · rw [h1] at h
    exact absurd (cubeForm_one (h.trans (show (1 : ℤ) ^ 3 = 1 by norm_num))) hno
  obtain ⟨l, hl, T, hT⟩ := euclid_VII_31_e h1
  have hTz : (N : ℤ) = (l : ℤ) * (T : ℤ) := by rw [hT]; rfl
  have hl2 : l ≠ 2 := by
    rintro rfl
    exact not_even_odd (X := (T : ℤ)) (m := m) (by linear_combination hm - hTz)
  obtain ⟨c, d, hc⟩ := odd_prime_divisor_form hl hl2 hpq ⟨T * (N : ℤ) ^ 2, by linear_combination h + (N : ℤ) ^ 2 * hTz⟩
  obtain ⟨hT0, hTN⟩ := factor_lt hl.1 hT hN
  obtain ⟨n, hn⟩ : ∃ n, (T : ℤ) = 2 * n + 1 := by
    rcases odd_or_even (T : ℤ) with ⟨j, hj⟩ | ho
    · exact (not_even_odd (X := (l : ℤ) * j) (m := m) (by linear_combination hm - hTz - (l : ℤ) * hj)).elim
    · exact ho
  have h' : p ^ 2 + 3 * q ^ 2 = l * (l * (l * (T : ℤ) ^ 3)) := by rw [h, hTz]; ring
  have key : ∃ P Q, IsCoprime P Q ∧ P ^ 2 + 3 * Q ^ 2 = (T : ℤ) ^ 3 ∧ (CubeForm P Q → CubeForm p q) := by
    rcases choose_sign hl hc h' with hd | hd
    · exact three_divisions hl hc hpq h' hd
    · exact three_divisions hl (d := -d) (by rw [hc]; ring) hpq h'
        (by rw [show c * q - -d * p = c * q + d * p by ring]; exact hd)
  obtain ⟨P, Q, cPQ, hPQ, himp⟩ := key
  exact ⟨T, hT0, hTN, P, Q, n, cPQ, hn, hPQ, fun hf => hno (himp hf)⟩

/-- `p² + 3q² = s³` with `p`, `q` prime to one another makes `s` positive. -/
theorem root_pos {p q s : ℤ} (hpq : IsCoprime p q) (h : p ^ 2 + 3 * q ^ 2 = s ^ 3) : 0 < s := by
  by_contra hs
  have h0 : 0 ≤ -s := by omega
  have h1 := mul_nonneg h0 (mul_nonneg h0 h0)
  rw [show -s * (-s * -s) = -(s ^ 3) by ring] at h1
  have h2 := form_pos hpq
  linarith

/-- **Euler's cube lemma**, proved. -/
theorem eulerCube : EulerCube := by
  intro p q s hgcd hodd h
  have hpq : IsCoprime p q := Int.isCoprime_iff_gcd_eq_one.mpr hgcd
  obtain ⟨k, hk⟩ := hodd
  obtain ⟨N, rfl, hN⟩ := to_nat (root_pos hpq h)
  have hsodd : ∃ m, (N : ℤ) = 2 * m + 1 := by
    rcases odd_or_even (N : ℤ) with ⟨j, hj⟩ | ho
    · rw [hj] at h
      exact (not_even_odd (X := 4 * j ^ 3 - q ^ 2 + p * q) (m := 2 * k ^ 2 + 2 * k)
        (by linear_combination (p + q + 2 * k + 1) * hk - h)).elim
    · exact ho
  obtain ⟨m, hm⟩ := hsodd
  by_contra hno
  exact descent Exception exception_step N hN ⟨p, q, m, hpq, hm, h, hno⟩

/-- **The exponent 3**: no `x, y, z`, none of them zero, with `x³ + y³ = z³`. Nothing is assumed. -/
theorem flt_three : Trial.FLT 3 := flt_three_of_euler eulerCube

/-- Hence every exponent that 3 measures. -/
theorem flt_of_three_dvd {n : ℕ} (h : 3 ∣ n) : Trial.FLT n := Trial.flt_of_dvd h flt_three

end LeanBoard.FermatEra.Trial3
