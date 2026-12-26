import LeanBoard.FermatEra.Library.Books

/-!
# Trial 1, target 2: it is enough to prove the theorem for 4 and for the odd primes

`FLT n`: no nonzero whole numbers with `xⁿ + yⁿ = zⁿ`. If `m ∣ n` and `FLT m`, then `FLT n`, since
`x^(mk) = (x^k)^m`. Every `n ≥ 3` is a multiple of 4 or of an odd prime. A prime is Euclid's (VII, definition 11):
a number measured by the unit alone, written `EPrime` here.
-/

namespace LeanBoard.FermatEra.Trial

open LeanBoard.FermatEra.Library

/-- Fermat's statement for the exponent `n`, in whole numbers. -/
def FLT (n : ℕ) : Prop := ∀ x y z : ℤ, x ≠ 0 → y ≠ 0 → z ≠ 0 → x ^ n + y ^ n ≠ z ^ n

/-- If the theorem holds for `m`, it holds for every multiple of `m`. -/
theorem flt_of_dvd {m n : ℕ} (hmn : m ∣ n) (hm : FLT m) : FLT n := by
  obtain ⟨k, rfl⟩ := hmn
  intro x y z hx hy hz h
  apply hm (x ^ k) (y ^ k) (z ^ k) (pow_ne_zero k hx) (pow_ne_zero k hy) (pow_ne_zero k hz)
  have e : ∀ w : ℤ, (w ^ k) ^ m = w ^ (m * k) := fun w => by ring
  rw [e, e, e]
  exact h

/-- A prime in Euclid's sense (VII, definition 11): more than one, and measured only by the unit and itself. -/
def EPrime (p : ℕ) : Prop := 1 < p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

/-! Whole-number bookkeeping. The era list refuses what `omega` leaves for `≤` goals and for sums on `ℕ`
(`Nat.lt_of_not_le`, `Int.natCast_add`, `Int.natCast_nonneg`), so these are done by hand. -/

theorem nat_dvd_trans {a b c : ℕ} (h1 : a ∣ b) (h2 : b ∣ c) : a ∣ c := by
  obtain ⟨u, rfl⟩ := h1
  obtain ⟨v, rfl⟩ := h2
  exact ⟨u * v, by ring⟩

/-- `0 < k + 1`, by evaluating the comparison: `Nat.ble 1 (k + 1)` reduces to `true` for every `k`. -/
theorem nat_succ_pos (k : ℕ) : 0 < k + 1 := of_decide_eq_true rfl

theorem nat_pos_of_ne_zero {m : ℕ} (h : m ≠ 0) : 0 < m := by
  cases m using Nat.casesOn with
  | zero => exact absurd rfl h
  | succ k => exact nat_succ_pos k

theorem nat_dvd_le {d n : ℕ} (h : d ∣ n) (hn : 0 < n) : d ≤ n := by
  obtain ⟨c, rfl⟩ := h
  by_cases hc : c = 0
  · rw [hc, show d * 0 = 0 by ring] at hn
    exact absurd hn (by decide)
  · exact Nat.le_mul_of_pos_right d (nat_pos_of_ne_zero hc)

/-- Every number is even or odd, by counting up. -/
theorem nat_parity (n : ℕ) : ∃ q, n = 2 * q ∨ n = 2 * q + 1 := by
  induction n using Nat.rec with
  | zero => exact ⟨0, Or.inl rfl⟩
  | succ k ih =>
    obtain ⟨q, h | h⟩ := ih
    · exact ⟨q, Or.inr (by rw [h])⟩
    · exact ⟨q + 1, Or.inl (by show k + 1 = 2 * (q + 1); rw [h]; ring)⟩

/-- No number is both even and odd. -/
theorem nat_even_ne_odd (a b : ℕ) : 2 * a ≠ 2 * b + 1 := by
  induction a using Nat.rec generalizing b with
  | zero =>
    intro h
    rw [show 2 * 0 = 0 by ring] at h
    exact Nat.noConfusion h
  | succ a ih =>
    intro h
    cases b using Nat.casesOn with
    | zero =>
      rw [show 2 * (a + 1) = 2 * a + 1 + 1 by ring, show 2 * 0 + 1 = 0 + 1 by ring] at h
      exact Nat.noConfusion h (fun h' => Nat.noConfusion h')
    | succ b =>
      rw [show 2 * (a + 1) = 2 * a + 1 + 1 by ring, show 2 * (b + 1) + 1 = 2 * b + 1 + 1 + 1 by ring] at h
      exact Nat.noConfusion h (fun h' => Nat.noConfusion h' (fun h'' => ih b h''))

theorem one_lt_of_ne {m : ℕ} (h0 : m ≠ 0) (h1 : m ≠ 1) : 1 < m := by
  have hpos := nat_pos_of_ne_zero h0
  rcases Nat.lt_or_gt_of_ne h1 with h | h
  · exfalso
    omega
  · exact h

theorem one_lt_odd (r : ℕ) : 1 < 2 * (r + 1) + 1 := by
  rw [show 2 * (r + 1) + 1 = 2 * r + 1 + 1 + 1 by ring]
  exact one_lt_of_ne (fun h => Nat.noConfusion h) (fun h => Nat.noConfusion h (fun h' => Nat.noConfusion h'))

/-- **Euclid VII.31** for `EPrime`, by descent: a number with no prime measure gives a smaller one. -/
theorem exists_eprime_dvd {n : ℕ} (hn : 1 < n) : ∃ p, EPrime p ∧ p ∣ n := by
  by_contra hno
  refine descent (fun n => 1 < n ∧ ¬ ∃ p, EPrime p ∧ p ∣ n) ?_ n (by omega) ⟨hn, hno⟩
  rintro m hm0 ⟨hm2, hmno⟩
  have hnp : ¬ EPrime m := fun hp => hmno ⟨m, hp, ⟨1, by ring⟩⟩
  have hex : ∃ d, d ∣ m ∧ d ≠ 1 ∧ d ≠ m := by
    by_contra hd
    apply hnp
    refine ⟨hm2, fun d hdm => ?_⟩
    by_contra h'
    exact hd ⟨d, hdm, fun e => h' (Or.inl e), fun e => h' (Or.inr e)⟩
  obtain ⟨d, hdm, hd1, hdm'⟩ := hex
  have hdle := nat_dvd_le hdm hm0
  have hd0 : d ≠ 0 := by
    rintro rfl
    obtain ⟨c, hc⟩ := hdm
    have hm00 : m = 0 := by rw [hc]; ring
    exact absurd (hm00 ▸ hm0) (by decide)
  refine ⟨d, nat_pos_of_ne_zero hd0, lt_of_le_of_ne' hdle (fun e => hdm' e.symm), one_lt_of_ne hd0 hd1, ?_⟩
  rintro ⟨p, hp, hpd⟩
  exact hmno ⟨p, hp, nat_dvd_trans hpd hdm⟩

/-- A measure of an odd number is odd (Euclid IX.21 to IX.34). -/
theorem odd_of_dvd_odd {p m : ℕ} (h : p ∣ 2 * m + 1) : ∃ s, p = 2 * s + 1 := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨s, hs | hs⟩ := nat_parity p
  · exfalso
    apply nat_even_ne_odd (s * c) m
    rw [hc, hs]
    ring
  · exact ⟨s, hs⟩

/-- Every number from 3 on is a multiple of 4 or of an odd prime. -/
theorem four_or_odd_prime {n : ℕ} (hn : 3 ≤ n) :
    4 ∣ n ∨ ∃ p, EPrime p ∧ (∃ s, p = 2 * s + 1) ∧ p ∣ n := by
  obtain ⟨q, rfl | rfl⟩ := nat_parity n
  · obtain ⟨r, rfl | rfl⟩ := nat_parity q
    · exact Or.inl ⟨r, by ring⟩
    · cases r using Nat.casesOn with
      | zero => exact absurd hn (by decide)
      | succ r =>
        obtain ⟨p, hp, hpm⟩ := exists_eprime_dvd (one_lt_odd r)
        exact Or.inr ⟨p, hp, odd_of_dvd_odd hpm, nat_dvd_trans hpm
          ⟨2, by show 2 * (2 * (r + 1) + 1) = (2 * (r + 1) + 1) * 2; ring⟩⟩
  · cases q using Nat.casesOn with
    | zero => exact absurd hn (by decide)
    | succ q =>
      obtain ⟨p, hp, hpm⟩ := exists_eprime_dvd (one_lt_odd q)
      exact Or.inr ⟨p, hp, odd_of_dvd_odd hpm, hpm⟩

/-- **The reduction**: the theorem for 4 and for every odd prime gives it for every exponent from 3 on. -/
theorem flt_of_four_and_odd_primes (h4 : FLT 4) (hp : ∀ p, EPrime p → (∃ s, p = 2 * s + 1) → FLT p) :
    ∀ n, 3 ≤ n → FLT n := by
  intro n hn
  rcases four_or_odd_prime hn with h | ⟨p, hpp, hpo, hpn⟩
  · exact flt_of_dvd h h4
  · exact flt_of_dvd hpn (hp p hpp hpo)

end LeanBoard.FermatEra.Trial
