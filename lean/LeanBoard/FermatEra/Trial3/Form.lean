import LeanBoard.FermatEra.Trial2.Abel
import LeanBoard.FermatEra.Trial2.Three

/-!
# Trial 3, target 1, part 1: order and parity, and dividing `p² + 3q²` by a prime `c² + 3d²`

Everything in whole numbers; `p + q√−3` never appears.

* `not_dvd_small`: a number does not measure a smaller positive one.
* `divide`: if `ℓ = c² + 3d²` is a prime and measures both `p² + 3q²` and `cq − dp`, then `p = cP − 3dQ`,
  `q = cQ + dP` with `p² + 3q² = ℓ(P² + 3Q²)`; `choose_sign`: `ℓ` measures `cq − dp` or `cq + dp`;
  `divide_again`: when `p`, `q` are prime to one another a second division goes the same way.
-/

namespace LeanBoard.FermatEra.Trial3

open LeanBoard.FermatEra.Library LeanBoard.FermatEra.Trial2

/-! ## Order and parity -/

theorem not_dvd_small {q m : ℤ} (h0 : 0 < m) (h1 : m < q) : ¬ q ∣ m := by
  rintro ⟨c, hc⟩
  have hq : 0 ≤ q := by omega
  rcases (show c ≤ 0 ∨ 1 ≤ c by omega) with h | h
  · have h2 := mul_nonneg hq (show 0 ≤ -c by omega)
    have e : q * -c = -(q * c) := by ring
    rw [e, ← hc] at h2
    omega
  · have h2 := mul_nonneg hq (show 0 ≤ c - 1 by omega)
    have e : q * (c - 1) = q * c - q := by ring
    rw [e, ← hc] at h2
    omega

theorem int_step {x : ℤ} (h : 0 ≤ x) : 0 ≤ x + 1 := by omega

theorem cast_nonneg' (n : ℕ) : (0 : ℤ) ≤ (n : ℤ) := by
  induction n using Nat.rec with
  | zero => exact (show (0 : ℤ) ≤ 0 by omega)
  | succ n ih => exact (show (0 : ℤ) ≤ (n : ℤ) + 1 from int_step ih)

theorem int_two {x : ℤ} (h : 0 ≤ x) : 1 < x + 2 := by omega

theorem int_one {x : ℤ} (h : 0 ≤ x) : 0 < x + 1 := by omega

/-- A number greater than one is `e + 2`. -/
theorem add_two_form {l : ℕ} (h : 1 < l) : ∃ e, l = e + 2 := by
  cases l using Nat.casesOn with
  | zero => exact absurd h (show ¬ 1 < 0 by omega)
  | succ l =>
    cases l using Nat.casesOn with
    | zero => exact absurd h (show ¬ 1 < 1 by omega)
    | succ e => exact ⟨e, rfl⟩

theorem cast_pos' {n : ℕ} (h : 0 < n) : (0 : ℤ) < (n : ℤ) := by
  cases n using Nat.casesOn with
  | zero => exact absurd h (show ¬ 0 < 0 by omega)
  | succ e => exact (show (0 : ℤ) < (e : ℤ) + 1 from int_one (cast_nonneg' e))

theorem nat_pos_gt {n : ℕ} (h : 1 < n) : 0 < n := by omega

theorem int_lt_of_not_le {a b : ℤ} (h : ¬ a ≤ b) : b < a := by omega

theorem int_le_lt {a b c : ℤ} (h1 : a ≤ b) (h2 : b < c) : a < c := by omega

theorem cast_gt {l : ℕ} (h : 1 < l) : (1 : ℤ) < (l : ℤ) := by
  obtain ⟨e, rfl⟩ := add_two_form h
  exact (show (1 : ℤ) < (e : ℤ) + 2 from int_two (cast_nonneg' e))

/-- Every number is `2n` or `2n + 1`. -/
theorem half (n : ℕ) : ∃ k, n = 2 * k ∨ n = 2 * k + 1 := by
  induction n using Nat.rec with
  | zero => exact ⟨0, Or.inl rfl⟩
  | succ n ih =>
    obtain ⟨k, rfl | rfl⟩ := ih
    · exact ⟨k, Or.inr rfl⟩
    · exact ⟨k + 1, Or.inl rfl⟩

/-- `N = l·T` with `l > 1` and `N > 0` makes `T` positive and smaller than `N`. -/
theorem factor_lt {N l T : ℕ} (hl : 1 < l) (h : N = l * T) (hN : 0 < N) : 0 < T ∧ T < N := by
  have hT : 0 < T := by
    cases T using Nat.casesOn with
    | zero =>
      rw [h] at hN
      exact absurd hN (show ¬ 0 < 0 by omega)
    | succ T => exact Trial.nat_succ_pos T
  obtain ⟨e, rfl⟩ := add_two_form hl
  refine ⟨hT, ?_⟩
  rw [show N = T + T * (e + 1) by rw [h]; ring]
  exact lt_add_of_pos_right T (mul_pos hT (Trial.nat_succ_pos e))

theorem odd_or_even (a : ℤ) : (∃ j, a = 2 * j) ∨ ∃ j, a = 2 * j + 1 := by
  rcases even_or_odd a with he | ho
  · obtain ⟨j, hj⟩ := Int.dvd_of_emod_eq_zero he
    exact Or.inl ⟨j, hj⟩
  · exact Or.inr (Trial.odd_witness ho)

/-- A prime other than 2 is odd. -/
theorem odd_of_eprime {l : ℕ} (hl : EPrime l) (h2 : l ≠ 2) : ∃ k : ℕ, l = 2 * k + 1 := by
  obtain ⟨k, hk | hk⟩ := half l
  · rcases hl.2 2 ⟨k, hk⟩ with h | h
    · exact absurd h (by omega)
    · exact absurd h.symm h2
  · exact ⟨k, hk⟩

/-- A positive whole number of `ℤ` is one of `ℕ`. -/
theorem to_nat {m : ℤ} (h : 0 < m) : ∃ M : ℕ, m = (M : ℤ) ∧ 0 < M :=
  ⟨Int.natAbs m, by omega, Int.natAbs_pos.mpr (by omega)⟩

theorem nat_lt_of_int {a b : ℕ} (h : (a : ℤ) < (b : ℤ)) : a < b := by
  have ha := cast_nonneg' a
  have h1 := mul_pos (show (0 : ℤ) < b - a by linarith) (show (0 : ℤ) < b + a by linarith)
  rw [show ((b : ℤ) - a) * (b + a) = (b : ℤ) ^ 2 - (a : ℤ) ^ 2 by ring] at h1
  have h2 : (a : ℤ) ^ 2 < (b : ℤ) ^ 2 := by linarith
  exact (show Int.natAbs (a : ℤ) < Int.natAbs (b : ℤ) from Int.natAbs_lt_iff_sq_lt.mpr h2)

/-- A prime does not measure 1. -/
theorem eprime_not_one {l : ℕ} (hl : EPrime l) : ¬ (l : ℤ) ∣ 1 := not_dvd_small (by omega) (cast_gt hl.1)

theorem dvd_of_sq {l : ℕ} (hl : EPrime l) {a : ℤ} (h : (l : ℤ) ∣ a ^ 2) : (l : ℤ) ∣ a := by
  rw [show a ^ 2 = a * a by ring] at h
  rcases euclid_VII_30_e hl h with h | h
  · exact h
  · exact h

theorem three_of_sq {a : ℤ} (h : (3 : ℤ) ∣ a ^ 2) : (3 : ℤ) ∣ a := by
  by_contra hn
  exact cop_contra (q := 3) (not_dvd_small (by omega) (by omega)) ((cop_three a hn).pow_left (m := 2)) h ⟨1, by ring⟩

/-- `p² + 3q²` is positive for `p`, `q` prime to one another. -/
theorem form_pos {p q : ℤ} (hpq : IsCoprime p q) : 0 < p ^ 2 + 3 * q ^ 2 := by
  have hp2 := sq_nonneg p
  have hq2 := sq_nonneg q
  by_cases hp : p = 0
  · by_cases hq : q = 0
    · obtain ⟨u, v, huv⟩ := hpq
      rw [hp, hq, show u * 0 + v * 0 = 0 by ring] at huv
      exact absurd huv (by omega)
    · have := sq_pos_of_ne_zero hq
      linarith
  · have := sq_pos_of_ne_zero hp
    linarith

/-- An odd cube `p² + 3q²` with `p`, `q` prime to one another is not measured by 3. -/
theorem not_three {p q s : ℤ} (hpq : IsCoprime p q) (h : p ^ 2 + 3 * q ^ 2 = s ^ 3) : ¬ (3 : ℤ) ∣ s := by
  rintro ⟨c, rfl⟩
  obtain ⟨a, rfl⟩ := three_of_sq (a := p) ⟨9 * c ^ 3 - q ^ 2, by linear_combination h⟩
  have e : (3 : ℤ) * q ^ 2 = 3 * (3 * (3 * c ^ 3 - a ^ 2)) := by linear_combination h
  have hq := three_of_sq ⟨3 * c ^ 3 - a ^ 2, mul_left_cancel₀ (show (3 : ℤ) ≠ 0 by omega) e⟩
  exact cop_contra (q := 3) (not_dvd_small (by omega) (by omega)) hpq ⟨a, rfl⟩ hq

/-! ## Dividing `p² + 3q²` by a prime `c² + 3d²` -/

/-- `ℓ` measures `cq − dp` or `cq + dp`: their product is `ℓq² − d²(p² + 3q²)`. -/
theorem choose_sign {l : ℕ} (hl : EPrime l) {c d p q N : ℤ} (hc : (l : ℤ) = c ^ 2 + 3 * d ^ 2)
    (h : p ^ 2 + 3 * q ^ 2 = l * N) : (l : ℤ) ∣ c * q - d * p ∨ (l : ℤ) ∣ c * q + d * p :=
  euclid_VII_30_e hl ⟨q ^ 2 - d ^ 2 * N, by linear_combination -(q ^ 2) * hc - d ^ 2 * h⟩

/-- **Division**: if the prime `ℓ = c² + 3d²` measures `cq − dp` and `p² + 3q² = ℓN`, then `p = cP − 3dQ`, `q = cQ + dP`
with `P² + 3Q² = N`. -/
theorem divide {l : ℕ} (hl : EPrime l) {c d p q N : ℤ} (hc : (l : ℤ) = c ^ 2 + 3 * d ^ 2)
    (h : p ^ 2 + 3 * q ^ 2 = l * N) (hd : (l : ℤ) ∣ c * q - d * p) :
    ∃ P Q, p = c * P - 3 * d * Q ∧ q = c * Q + d * P ∧ P ^ 2 + 3 * Q ^ 2 = N := by
  have hl0 : (l : ℤ) ≠ 0 := by
    have := cast_gt hl.1
    exact (show (0 : ℤ) < l by linarith).ne'
  obtain ⟨Q, hQ⟩ := hd
  obtain ⟨P, hP⟩ : (l : ℤ) ∣ c * p + 3 * d * q := dvd_of_sq hl
    ⟨(c ^ 2 + 3 * d ^ 2) * N - 3 * (c * q - d * p) * Q, by
      linear_combination (c ^ 2 + 3 * d ^ 2) * h - 3 * (c * q - d * p) * hQ⟩
  have hp : p = c * P - 3 * d * Q :=
    mul_left_cancel₀ hl0 (by linear_combination p * hc + c * hP - 3 * d * hQ)
  have hq : q = c * Q + d * P := mul_left_cancel₀ hl0 (by linear_combination q * hc + c * hQ + d * hP)
  refine ⟨P, Q, hp, hq, mul_left_cancel₀ hl0 ?_⟩
  rw [← h, hp, hq, hc]
  ring

/-- **A second division goes the same way**: if `p = cP − 3dQ`, `q = cQ + dP` are prime to one another and `ℓ =
c² + 3d²`
measures `P² + 3Q²`, then `P`, `Q` divide with the same sign (with the other sign `ℓ` would measure `p` and `q`). -/
theorem divide_again {l : ℕ} (hl : EPrime l) {c d p q P Q N : ℤ} (hc : (l : ℤ) = c ^ 2 + 3 * d ^ 2)
    (hpq : IsCoprime p q) (hp : p = c * P - 3 * d * Q) (hq : q = c * Q + d * P) (h : P ^ 2 + 3 * Q ^ 2 = l * N) :
    ∃ P' Q', P = c * P' - 3 * d * Q' ∧ Q = c * Q' + d * P' ∧ P' ^ 2 + 3 * Q' ^ 2 = N := by
  rcases choose_sign hl hc h with h1 | h1
  · exact divide hl hc h h1
  · exfalso
    obtain ⟨A, B, hA, hB, -⟩ := divide hl (d := -d) (by rw [hc]; ring) h
      (by rw [show c * Q - -d * P = c * Q + d * P by ring]; exact h1)
    refine cop_contra (eprime_not_one hl) hpq ⟨A, ?_⟩ ⟨B, ?_⟩
    · rw [hp, hA, hB, hc]; ring
    · rw [hq, hA, hB, hc]; ring

/-- `P`, `Q` are prime to one another when `cP − 3dQ` and `cQ + dP` are. -/
theorem cop_of_mul {c d P Q : ℤ} (h : IsCoprime (c * P - 3 * d * Q) (c * Q + d * P)) : IsCoprime P Q := by
  obtain ⟨u, v, huv⟩ := h
  exact ⟨u * c + v * d, v * c - 3 * u * d, by linear_combination huv⟩

end LeanBoard.FermatEra.Trial3
