import Mathlib
import LeanBoard.Proofs.Erdos1084EasyUpperD2.CountByOrientation
import LeanBoard.Proofs.Erdos1084EasyUpperD2.DistOfInner
import LeanBoard.Proofs.Erdos1084EasyUpperD2.ExistsTop
import LeanBoard.Proofs.Erdos1084EasyUpperD2.SectorInner
import LeanBoard.Proofs.Erdos889V0Gt1.Bridge
import LeanBoard.Proofs.Erdos889V0Gt1.EvenExponent
import LeanBoard.Proofs.Erdos889V0Gt1.OtherPrime
import LeanBoard.Proofs.Erdos889V0Gt1.Split
import LeanBoard.Proofs.Erdos269Infinite.Enum
import LeanBoard.Proofs.Erdos269Infinite.SumInvSq
import LeanBoard.Proofs.Erdos269Infinite.LacunarySummable
import LeanBoard.Proofs.Erdos269Infinite.SmallProduct
import LeanBoard.Proofs.Erdos269Infinite.SmoothCount

open scoped EuclideanGeometry Finset
open Erdos1084 Erdos889 Erdos269
abbrev T01 : Prop := ∀ m : ℕ, 5 ≤ m → ∀ c : ℕ, 2 ^ m + 1 ≠ 3 ^ c
abbrev T02 : Prop := ∀ m : ℕ, 4 ≤ m → ∀ c : ℕ, 2 ^ m + 1 ≠ 3 ^ c
abbrev F01 : Prop := ∀ m : ℕ, 3 ≤ m → ∀ c : ℕ, 2 ^ m + 1 ≠ 3 ^ c
abbrev F02 : Prop := ∀ m c : ℕ, 2 ^ m + 1 ≠ 3 ^ c
abbrev T03 : Prop := ∀ m : ℕ, 5 ≤ m → ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∣ 2 ^ m + 1
abbrev T16 : Prop := ∀ m : ℕ, 4 ≤ m → ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∣ 2 ^ m + 1
abbrev F03 : Prop := ∀ m : ℕ, 3 ≤ m → ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∣ 2 ^ m + 1
abbrev F04 : Prop := ∀ m : ℕ, 5 ≤ m → ∀ q : ℕ, q.Prime → q ∣ 2 ^ m + 1 → q ≠ 2 ∧ q ≠ 3
abbrev T04 : Prop := ∀ t : ℕ, 2 ≤ t → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ 2 ^ (2 * t) - 1 ∧ q ∣ 2 ^ (2 * t) - 1
abbrev F05 : Prop := ∀ t : ℕ, 1 ≤ t → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ 2 ^ (2 * t) - 1 ∧ q ∣ 2 ^ (2 * t) - 1
abbrev F06 : Prop := ∀ t : ℕ, 2 ≤ t → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ 2 ^ t - 1 ∧ q ∣ 2 ^ t - 1
abbrev F07 : Prop := ∀ t : ℕ, 2 ≤ t → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ 2 ^ (2 * t) + 1 ∧ q ∣ 2 ^ (2 * t) + 1
abbrev F08 : Prop := ∀ t : ℕ, 2 ≤ t → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ 2 ^ (2 * t + 1) - 1 ∧ q ∣ 2 ^ (2 * t + 1) - 1
abbrev T05 : Prop := ∀ x : ℕ, 2 ∣ x → (∃ a : ℕ, x = 2 ^ a) ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ x ∧ q ∣ x
abbrev T15 : Prop := ∀ x : ℕ, 2 ∣ x → (∃ a : ℕ, x = 2 ^ (a + 1)) ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ x ∧ q ∣ x
abbrev F09 : Prop := ∀ x : ℕ, (∃ a : ℕ, x = 2 ^ a) ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ x ∧ q ∣ x
abbrev T06 : Prop := ∀ n k p q : ℕ, n + k ≠ 0 → p.Prime → q.Prime → p ≠ q → k < p → k < q → p ∣ n + k → q ∣ n + k → 1 < v₀ n
abbrev F10 : Prop := ∀ n k p q : ℕ, p.Prime → q.Prime → p ≠ q → k < p → k < q → p ∣ n + k → q ∣ n + k → 1 < v₀ n
abbrev F11 : Prop := ∀ n k p q : ℕ, n + k ≠ 0 → p.Prime → q.Prime → k < p → k < q → p ∣ n + k → q ∣ n + k → 1 < v₀ n
abbrev T07 : Prop := ∀ a b c d : ℝ, a ^ 2 + b ^ 2 = 1 → c ^ 2 + d ^ 2 = 1 → (0 < b ∨ (b = 0 ∧ 0 < a)) → (0 < d ∨ (d = 0 ∧ 0 < c)) → (1 / 2 < a ↔ 1 / 2 < c) → (-(1 / 2) < a ↔ -(1 / 2) < c) → 1 / 2 < a * c + b * d
abbrev T08 : Prop := ∀ a b c d : ℝ, a ^ 2 + b ^ 2 = 1 → c ^ 2 + d ^ 2 = 1 → (0 < b ∨ (b = 0 ∧ 0 < a)) → (0 < d ∨ (d = 0 ∧ 0 < c)) → (1 / 2 < a ↔ 1 / 2 < c) → (-(1 / 2) < a ↔ -(1 / 2) < c) → 1 / 2 ≤ a * c + b * d
abbrev F12 : Prop := ∀ a b c d : ℝ, a ^ 2 + b ^ 2 = 1 → c ^ 2 + d ^ 2 = 1 → (0 < b ∨ (b = 0 ∧ 0 < a)) → (0 < d ∨ (d = 0 ∧ 0 < c)) → (1 / 2 < a ↔ 1 / 2 < c) → (-(1 / 2) ≤ a ↔ -(1 / 2) ≤ c) → 1 / 2 < a * c + b * d
abbrev F13 : Prop := ∀ a b c d : ℝ, a ^ 2 + b ^ 2 = 1 → c ^ 2 + d ^ 2 = 1 → (0 < b ∨ (b = 0 ∧ 0 < a)) → (0 < d ∨ (d = 0 ∧ 0 < c)) → (1 / 2 < a ↔ 1 / 2 < c) → 1 / 2 < a * c + b * d
abbrev F14 : Prop := ∀ a b c d : ℝ, a ^ 2 + b ^ 2 = 1 → c ^ 2 + d ^ 2 = 1 → (0 < b ∨ (b = 0 ∧ 0 < a)) → (0 < d ∨ (d = 0 ∧ 0 < c)) → (-(1 / 2) < a ↔ -(1 / 2) < c) → 1 / 2 < a * c + b * d
abbrev F15 : Prop := ∀ a b c d : ℝ, a ^ 2 + b ^ 2 = 1 → c ^ 2 + d ^ 2 = 1 → (0 < b ∨ (b = 0 ∧ 0 < a)) → (0 < d ∨ (d = 0 ∧ 0 < c)) → (1 / 2 < a ↔ 1 / 2 < c) → (-(1 / 2) < a ↔ -(1 / 2) < c) → 1 / 2 < a * c - b * d
abbrev F16 : Prop := ∀ a b c d : ℝ, a ^ 2 + b ^ 2 = 1 → c ^ 2 + d ^ 2 = 1 → (0 < b ∨ (b = 0 ∧ 0 < a)) → (0 < d ∨ (d = 0 ∧ 0 < c)) → (1 / 2 < a ↔ 1 / 2 < c) → (-(1 / 2) < a ↔ -(1 / 2) < c) → 3 / 5 < a * c + b * d
abbrev F17 : Prop := ∀ a b c d : ℝ, c ^ 2 + d ^ 2 = 1 → (0 < b ∨ (b = 0 ∧ 0 < a)) → (0 < d ∨ (d = 0 ∧ 0 < c)) → (1 / 2 < a ↔ 1 / 2 < c) → (-(1 / 2) < a ↔ -(1 / 2) < c) → 1 / 2 < a * c + b * d
abbrev F18 : Prop := ∀ a b c d : ℝ, a ^ 2 + b ^ 2 = 1 → c ^ 2 + d ^ 2 = 1 → 0 ≤ b → 0 ≤ d → (1 / 2 < a ↔ 1 / 2 < c) → (-(1 / 2) < a ↔ -(1 / 2) < c) → 1 / 2 < a * c + b * d
abbrev T09 : Prop := ∀ p q q' : ℝ^ 2, dist p q = 1 → dist p q' = 1 → 1 / 2 < (q 0 - p 0) * (q' 0 - p 0) + (q 1 - p 1) * (q' 1 - p 1) → dist q q' < 1
abbrev F19 : Prop := ∀ p q q' : ℝ^ 2, dist p q = 1 → 1 / 2 < (q 0 - p 0) * (q' 0 - p 0) + (q 1 - p 1) * (q' 1 - p 1) → dist q q' < 1
abbrev F20 : Prop := ∀ p q q' : ℝ^ 2, dist p q = 1 → dist p q' = 1 → 1 / 3 < (q 0 - p 0) * (q' 0 - p 0) + (q 1 - p 1) * (q' 1 - p 1) → dist q q' < 1
abbrev T10 : Prop := ∀ s : Finset (ℝ^ 2), s.Nonempty → ∃ p ∈ s, ∀ q ∈ s, ¬(p 1 < q 1 ∨ (p 1 = q 1 ∧ p 0 < q 0))
abbrev F21 : Prop := ∀ s : Finset (ℝ^ 2), ∃ p ∈ s, ∀ q ∈ s, ¬(p 1 < q 1 ∨ (p 1 = q 1 ∧ p 0 < q 0))
abbrev F22 : Prop := ∀ s : Finset (ℝ^ 2), s.Nonempty → ∃ p ∈ s, ∀ q ∈ s, ¬(p 1 ≤ q 1 ∨ (p 1 = q 1 ∧ p 0 < q 0))
abbrev F23 : Prop := ∀ s : Finset (ℝ^ 2), s.Nonempty → ∃ p ∈ s, ∀ q ∈ s, q ≠ p → q 1 < p 1
abbrev T11 : Prop := ∀ (X : Type) [MetricSpace X] (s : Finset X) (r : X → X → Prop) [DecidableRel r], (∀ p q, p ≠ q → r p q ∨ r q p) → unitDistNum s ≤ ∑ p ∈ s, #{q ∈ s | r p q ∧ dist p q = 1}
abbrev F24 : Prop := ∀ (s : Finset ℝ) (r : ℝ → ℝ → Prop) [DecidableRel r], unitDistNum s ≤ ∑ p ∈ s, #{q ∈ s | r p q ∧ dist p q = 1}
abbrev T12 : Prop := ∀ M : ℕ, 0 < M → ∀ S : Finset ℕ, (∀ m ∈ S, M ≤ m) → ∑ m ∈ S, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 2 / M
abbrev F25 : Prop := ∀ M : ℕ, ∀ S : Finset ℕ, (∀ m ∈ S, M ≤ m) → ∑ m ∈ S, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 2 / M
abbrev F26 : Prop := ∀ M : ℕ, 0 < M → ∀ S : Finset ℕ, (∀ m ∈ S, M ≤ m) → ∑ m ∈ S, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 1 / M
abbrev F27 : Prop := ∀ M : ℕ, 0 < M → ∀ S : Finset ℕ, (∀ m ∈ S, M ≤ m) → ∑ m ∈ S, (1 : ℝ) / (m : ℝ) ≤ 2 / M
abbrev F28 : Prop := ∀ M : ℕ, 0 < M → ∀ S : Finset ℕ, (∀ m ∈ S, m ≤ M) → ∑ m ∈ S, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 2 / M
abbrev T13 : Prop := ∀ (P : Set ℕ) (ε : ℝ), 0 < ε → ∀ X : ℕ, (∀ p ∈ P, ∀ p' ∈ P, X ≤ p → p < p' → (1 + ε) * (p : ℝ) ≤ p') → Summable (P.indicator fun n : ℕ => (1 : ℝ) / n)
abbrev F29 : Prop := ∀ (P : Set ℕ) (ε : ℝ) (X : ℕ), (∀ p ∈ P, ∀ p' ∈ P, X ≤ p → p < p' → (1 + ε) * (p : ℝ) ≤ p') → Summable (P.indicator fun n : ℕ => (1 : ℝ) / n)
abbrev T14 : Prop := ∀ (P : Set ℕ), Summable (P.indicator fun n : ℕ => (1 : ℝ) / n) → ∀ δ : ℝ, 0 < δ → ∃ F : Finset ℕ, (∀ q ∈ F, q.Prime ∧ q ∉ P) ∧ ∏ q ∈ F, (1 - 1 / (q : ℝ)) < δ
abbrev F30 : Prop := ∀ (P : Set ℕ), Summable (P.indicator fun n : ℕ => (1 : ℝ) / n) → ∀ δ : ℝ, ∃ F : Finset ℕ, (∀ q ∈ F, q.Prime ∧ q ∉ P) ∧ ∏ q ∈ F, (1 - 1 / (q : ℝ)) < δ
open scoped Classical in abbrev T17 : Prop := ∀ (P : Set ℕ) (F : Finset ℕ), (∀ q ∈ F, q.Prime ∧ q ∉ P) → ∀ x : ℕ, (((Finset.range x).filter (HasPrimeFactorsIn P)).card : ℝ) ≤ x * ∏ q ∈ F, (1 - 1 / (q : ℝ)) + ∏ q ∈ F, (q : ℝ)
open scoped Classical in abbrev F31 : Prop := ∀ (P : Set ℕ) (F : Finset ℕ), (∀ q ∈ F, q.Prime ∧ q ∉ P) → ∀ x : ℕ, (((Finset.range x).filter (HasPrimeFactorsIn P)).card : ℝ) ≤ x * ∏ q ∈ F, (1 - 1 / (q : ℝ))
open scoped Classical in abbrev F32 : Prop := ∀ (P : Set ℕ) (F : Finset ℕ), (∀ q ∈ F, q.Prime) → ∀ x : ℕ, (((Finset.range x).filter (HasPrimeFactorsIn P)).card : ℝ) ≤ x * ∏ q ∈ F, (1 - 1 / (q : ℝ)) + ∏ q ∈ F, (q : ℝ)
abbrev F33 : Prop := ∀ L : ℕ → ℕ, (∀ n, 0 < L n) → (∀ m n, m ≤ n → L m ∣ L n) → Summable (fun n => (1 : ℝ) / L n) → Irrational (∑' n, (1 : ℝ) / L n)
abbrev F34 : Prop := ∀ P : Set ℕ, (∀ p ∈ P, p.Prime) → StrictMono (a P) ∧ (∀ n, HasPrimeFactorsIn P (a P n)) ∧ ∀ m, HasPrimeFactorsIn P m → ∃ n, a P n = m
abbrev F35 : Prop := ∀ P : Set ℕ, (∀ p ∈ P, p.Prime) → P.Infinite → (∀ n, 0 < partialLcm P n) ∧ ∀ m n, m ≤ n → partialLcm P n ∣ partialLcm P m
abbrev F36 : Prop := ∀ P : Set ℕ, (∀ p ∈ P, p.Prime) → P.Infinite → ∀ q ∈ P, ∀ n : ℕ, (partialLcm P n).factorization q = Nat.log q (a P n)

/-! # Every control is true and every variant is false -/

theorem T01_true : T01 := fun _ hm c => two_pow_add_one_ne_three_pow hm c
theorem T02_true : T02 := by
  intro m hm c
  rcases Nat.lt_or_ge m 5 with h | h
  · have : m = 4 := by omega
    subst this
    intro hc
    have h3 : c < 3 := by
      by_contra hcon
      have : 3 ^ 3 ≤ 3 ^ c := Nat.pow_le_pow_right (by norm_num) (by omega)
      norm_num at hc this
      omega
    interval_cases c <;> simp at hc
  · exact two_pow_add_one_ne_three_pow h c
theorem F01_false : ¬ F01 := fun h => h 3 (by norm_num) 2 (by norm_num)
theorem F02_false : ¬ F02 := fun h => h 1 1 (by norm_num)
theorem T03_true : T03 := fun _ hm => exists_prime_dvd_two_pow_add_one hm
theorem T16_true : T16 := by
  intro m hm
  rcases Nat.lt_or_ge m 5 with h | h
  · have : m = 4 := by omega
    subst this
    exact ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact exists_prime_dvd_two_pow_add_one h
theorem F03_false : ¬ F03 := fun h => by
  obtain ⟨q, hq, _, h3, hd⟩ := h 3 le_rfl
  have : q ∣ 3 ^ 2 := by norm_num at hd ⊢; exact hd
  exact h3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow this))
theorem F04_false : ¬ F04 := fun h => (h 5 le_rfl 3 Nat.prime_three (by norm_num)).2 rfl

lemma no_two_primes {N : ℕ} (hN : N.Prime) :
    ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ N ∧ q ∣ N := by
  rintro ⟨p, q, hp, hq, hne, hpd, hqd⟩
  exact hne (((Nat.prime_dvd_prime_iff_eq hp hN).mp hpd).trans
    ((Nat.prime_dvd_prime_iff_eq hq hN).mp hqd).symm)

theorem T04_true : T04 := fun _ ht => exists_two_primes_dvd_two_pow_even_sub_one ht
theorem F05_false : ¬ F05 := fun h =>
  no_two_primes (show (2 ^ (2 * 1) - 1).Prime by norm_num) (h 1 le_rfl)
theorem F06_false : ¬ F06 := fun h =>
  no_two_primes (show (2 ^ 2 - 1).Prime by norm_num) (h 2 le_rfl)
theorem F07_false : ¬ F07 := fun h =>
  no_two_primes (show (2 ^ (2 * 2) + 1).Prime by norm_num) (h 2 le_rfl)
theorem F08_false : ¬ F08 := fun h =>
  no_two_primes (show (2 ^ (2 * 2 + 1) - 1).Prime by norm_num) (h 2 le_rfl)
theorem T05_true : T05 := fun _ hx => eq_two_pow_or_two_primes_of_even hx
theorem T15_true : T15 := by
  intro x hx
  rcases eq_two_pow_or_two_primes_of_even hx with ⟨a, ha⟩ | h
  · rcases a with _ | a
    · subst ha; norm_num at hx
    · exact .inl ⟨a, ha⟩
  · exact .inr h
theorem F09_false : ¬ F09 := fun h => by
  rcases h 3 with ⟨a, ha⟩ | h2
  · have : 2 ∣ 3 := by
      rcases a with _ | a
      · norm_num at ha
      · rw [ha]; exact dvd_pow_self 2 (Nat.succ_ne_zero a)
    omega
  · exact no_two_primes Nat.prime_three h2
theorem T06_true : T06 := fun _ _ _ _ h0 hp hq hpq hkp hkq hpn hqn =>
  one_lt_v₀_of_two_primes h0 hp hq hpq hkp hkq hpn hqn

lemma v_zero (k : ℕ) : v 0 k = 0 := by
  unfold v
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp hall
  rcases k with _ | k
  · simp at hp
  · exact hall 0 (by simp) (by simp)
theorem F10_false : ¬ F10 := fun h => by
  have h1 := h 0 0 2 3 Nat.prime_two Nat.prime_three (by norm_num) (by norm_num) (by norm_num)
    (dvd_zero _) (dvd_zero _)
  have : v₀ 0 = 0 := by unfold v₀; simp [v_zero]
  rw [this] at h1
  exact absurd h1 (by norm_num)

lemma v_one_le (k : ℕ) : v 1 k ≤ 1 := by
  unfold v
  rw [Finset.card_le_one]
  have key : ∀ p ∈ ((1 + k).primeFactors.filter fun p => ∀ i ∈ Finset.range k, ¬ p ∣ 1 + i),
      p = 1 + k := by
    intro p hp
    rw [Finset.mem_filter, Nat.mem_primeFactors] at hp
    obtain ⟨⟨hpp, hpd, _⟩, hall⟩ := hp
    by_contra hne
    have hle : p ≤ 1 + k := Nat.le_of_dvd (by omega) hpd
    have h1 : 1 ≤ p := hpp.one_lt.le
    exact hall (p - 1) (Finset.mem_range.mpr (by omega)) (by rw [Nat.add_sub_cancel' h1])
  intro a ha b hb
  rw [key a ha, key b hb]
theorem F11_false : ¬ F11 := fun h => by
  have h1 := h 1 2 3 3 (by norm_num) Nat.prime_three Nat.prime_three (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have : v₀ 1 ≤ 1 := iSup_le fun k => by exact_mod_cast v_one_le k
  exact absurd h1 (not_lt.mpr this)

theorem T07_true : T07 := fun _ _ _ _ h1 h2 hab hcd hr hl => sector_inner h1 h2 hab hcd hr hl
theorem T08_true : T08 := fun _ _ _ _ h1 h2 hab hcd hr hl => (sector_inner h1 h2 hab hcd hr hl).le
theorem F12_false : ¬ F12 := fun h => by
  have hs : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hp : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  have := h (-1/2) (√3/2) (1/2) (√3/2) (by nlinarith) (by nlinarith) (Or.inl (by positivity))
    (Or.inl (by positivity)) (by norm_num) (by norm_num)
  nlinarith
theorem F13_false : ¬ F13 := fun h => by
  have := h (5/13) (12/13) (-4/5) (3/5) (by norm_num) (by norm_num) (Or.inl (by norm_num))
    (Or.inl (by norm_num)) (by norm_num)
  norm_num at this
theorem F14_false : ¬ F14 := fun h => by
  have := h (4/5) (3/5) (-5/13) (12/13) (by norm_num) (by norm_num) (Or.inl (by norm_num))
    (Or.inl (by norm_num)) (by norm_num)
  norm_num at this
theorem F15_false : ¬ F15 := fun h => by
  have := h 0 1 0 1 (by norm_num) (by norm_num) (Or.inl (by norm_num))
    (Or.inl (by norm_num)) (by norm_num) (by norm_num)
  norm_num at this
theorem F16_false : ¬ F16 := fun h => by
  have := h 1 0 (3/5) (4/5) (by norm_num) (by norm_num) (Or.inr ⟨rfl, by norm_num⟩)
    (Or.inl (by norm_num)) (by norm_num) (by norm_num)
  norm_num at this
theorem F17_false : ¬ F17 := fun h => by
  have := h 0 (1/10) 0 1 (by norm_num) (Or.inl (by norm_num))
    (Or.inl (by norm_num)) (by norm_num) (by norm_num)
  norm_num at this
theorem F18_false : ¬ F18 := fun h => by
  have hs : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hp : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  have := h (-1) 0 (-1/2) (√3/2) (by norm_num) (by nlinarith) le_rfl (by positivity)
    (by norm_num) (by norm_num)
  norm_num at this

theorem T09_true : T09 := fun _ _ _ hq hq' h => dist_lt_one_of_inner hq hq' h
theorem F19_false : ¬ F19 := fun h => by
  have := h !₂[0, 0] !₂[1, 0] !₂[2, 0] (by simp [EuclideanSpace.dist_eq, Fin.sum_univ_two])
    (by norm_num)
  simp [EuclideanSpace.dist_eq, Fin.sum_univ_two] at this
  norm_num [Real.dist_eq] at this
theorem F20_false : ¬ F20 := fun h => by
  have := h !₂[0, 0] !₂[1, 0] !₂[5/13, 12/13] (by simp [EuclideanSpace.dist_eq, Fin.sum_univ_two])
    (by
      rw [EuclideanSpace.dist_eq, Real.sqrt_eq_one]
      norm_num [Fin.sum_univ_two, Real.dist_eq])
    (by norm_num)
  rw [EuclideanSpace.dist_eq, Real.sqrt_lt' one_pos] at this
  norm_num [Fin.sum_univ_two, Real.dist_eq] at this
theorem T10_true : T10 := fun _ hs => exists_top hs
theorem F21_false : ¬ F21 := fun h => by
  obtain ⟨p, hp, _⟩ := h ∅
  simp at hp
theorem F22_false : ¬ F22 := fun h => by
  obtain ⟨p, hp, hq⟩ := h {0} (by simp)
  exact hq p hp (Or.inl le_rfl)
theorem F23_false : ¬ F23 := fun h => by
  classical
  have hne : (!₂[0, 0] : ℝ^ 2) ≠ !₂[1, 0] := by
    intro e
    have := congrArg (fun v => v 0) e
    simp at this
  obtain ⟨p, hp, hq⟩ := h {!₂[0, 0], !₂[1, 0]} (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl
  · have := hq !₂[1, 0] (by simp) hne.symm
    simp at this
  · have := hq !₂[0, 0] (by simp) hne
    simp at this
theorem T11_true : T11 := fun _ _ s r _ hr => unitDistNum_le_sum s r hr
theorem F24_false : ¬ F24 := fun h => by
  have h1 := h {0, 1} (fun _ _ => False)
  have hmem : s((0 : ℝ), (1 : ℝ)) ∈ ({0, 1} : Finset ℝ).sym2 := by simp
  have hd : dist (s((0 : ℝ), (1 : ℝ))).out.1 (s((0 : ℝ), (1 : ℝ))).out.2 = 1 := by
    have e : s((s((0 : ℝ), (1 : ℝ))).out.1, (s((0 : ℝ), (1 : ℝ))).out.2) = s(0, 1) :=
      Quot.out_eq _
    rcases Sym2.eq_iff.mp e with ⟨x, y⟩ | ⟨x, y⟩ <;> simp [x, y]
  have hpos : 0 < unitDistNum ({0, 1} : Finset ℝ) :=
    Finset.card_pos.mpr ⟨s(0, 1), Finset.mem_filter.mpr ⟨hmem, hd⟩⟩
  simp at h1
  omega

theorem T12_true : T12 := by
  intro M hM S hS
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp; positivity
  · have hsub : S ⊆ Finset.Ioo (M - 1) (S.max' hne + 1) := by
      intro m hm
      rw [Finset.mem_Ioo]
      have h1 := hS m hm
      have h2 := S.le_max' m hm
      omega
    calc ∑ m ∈ S, (1 : ℝ) / (m : ℝ) ^ 2
        ≤ ∑ m ∈ Finset.Ioo (M - 1) (S.max' hne + 1), (1 : ℝ) / (m : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = ∑ m ∈ Finset.Ioo (M - 1) (S.max' hne + 1), ((m : ℝ) ^ 2)⁻¹ := by simp [one_div]
      _ ≤ 2 / (((M - 1 : ℕ) : ℝ) + 1) := sum_Ioo_inv_sq_le _ _
      _ = 2 / M := by rw [← Nat.cast_add_one, Nat.sub_add_cancel hM]
theorem F25_false : ¬ F25 := fun h => by
  have := h 0 {1} (by simp)
  norm_num at this
theorem F26_false : ¬ F26 := fun h => by
  have := h 1 one_pos {1, 2} (by intro m hm; simp at hm; omega)
  norm_num [Finset.sum_pair] at this
theorem F27_false : ¬ F27 := fun h => by
  have := h 1 one_pos {1, 2, 3, 4} (by intro m hm; simp at hm; omega)
  norm_num [Finset.sum_insert] at this
theorem F28_false : ¬ F28 := fun h => by
  have := h 3 (by norm_num) {1} (by simp)
  norm_num at this
theorem F29_false : ¬ F29 := fun h => by
  have := h Set.univ 0 0 (by intro p _ p' _ _ hlt; simpa using hlt.le)
  rw [Set.indicator_univ] at this
  exact Real.not_summable_one_div_natCast this
theorem F30_false : ¬ F30 := fun h => by
  obtain ⟨F, hF, hlt⟩ := h ∅ (by simp [summable_zero]) 0
  have : (0 : ℝ) ≤ ∏ q ∈ F, (1 - 1 / (q : ℝ)) := Finset.prod_nonneg fun q hq => by
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (hF q hq).1.one_lt.le
    rw [sub_nonneg, div_le_one (by linarith)]
    exact hq1
  linarith

open scoped Classical in
theorem F31_false : ¬ F31 := fun h => by
  have h1 := h {5} {2, 3} (by intro q hq; simp at hq; rcases hq with rfl | rfl <;> norm_num) 2
  have hs : HasPrimeFactorsIn {5} 1 :=
    ⟨one_pos, fun p hp hd => absurd (Nat.dvd_one.mp hd ▸ hp) Nat.not_prime_one⟩
  have hc : 0 < ((Finset.range 2).filter (HasPrimeFactorsIn {5})).card :=
    Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨by simp, hs⟩⟩
  have hc' : (1 : ℝ) ≤ ((Finset.range 2).filter (HasPrimeFactorsIn {5})).card := by exact_mod_cast hc
  norm_num [Finset.prod_pair] at h1
  linarith
open scoped Classical in
theorem F32_false : ¬ F32 := fun h => by
  have h1 := h {p | p.Prime} {2} (by intro q hq; simp at hq; subst hq; norm_num) 10
  have hsub : Finset.Icc 1 9 ⊆ (Finset.range 10).filter (HasPrimeFactorsIn {p | p.Prime}) := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, fun p hp _ => hp⟩
  have hc := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hc
  have hc' : (9 : ℝ) ≤ ((Finset.range 10).filter (HasPrimeFactorsIn {p | p.Prime})).card := by
    exact_mod_cast hc
  norm_num at h1
  linarith

theorem F33_false : ¬ F33 := fun h => by
  have hirr := h (fun n => 2 ^ n) (fun n => by positivity) (fun m n hmn => pow_dvd_pow 2 hmn)
    (by simpa [one_div, inv_pow] using summable_geometric_two)
  have e : (∑' n : ℕ, (1 : ℝ) / ((2 ^ n : ℕ) : ℝ)) = 2 := by
    simpa [one_div, inv_pow] using tsum_geometric_two
  rw [e] at hirr
  exact (Nat.not_irrational 2) (by exact_mod_cast hirr)
theorem F34_false : ¬ F34 := fun h => by
  obtain ⟨hmono, hsm, _⟩ := h ∅ (by simp)
  have one : ∀ n, a ∅ n = 1 := fun n => by
    obtain ⟨_, hp⟩ := hsm n
    by_contra hne
    obtain ⟨p, hpp, hpd⟩ := Nat.exists_prime_and_dvd hne
    exact hp p hpp hpd
  have := hmono Nat.zero_lt_one
  rw [one 0, one 1] at this
  exact lt_irrefl _ this
lemma inf_smooth : (Set.ofPred (HasPrimeFactorsIn {p | p.Prime})).Infinite := by
  have : Set.ofPred (HasPrimeFactorsIn {p | p.Prime}) = Set.Ioi 0 := by
    ext n
    exact ⟨fun h => h.1, fun h => ⟨h, fun p hp _ => hp⟩⟩
  rw [this]
  exact Set.Ioi_infinite 0
/-- `a_enum` for the set of all primes, proved here because the plan's `a_enum` is still `sorry`. -/
lemma a_enum_primes : StrictMono (a {p | p.Prime}) ∧
    (∀ n, HasPrimeFactorsIn {p | p.Prime} (a {p | p.Prime} n)) ∧
    ∀ m, HasPrimeFactorsIn {p | p.Prime} m → ∃ n, a {p | p.Prime} n = m := by
  classical
  exact ⟨Nat.nth_strictMono inf_smooth, fun n => Nat.nth_mem_of_infinite inf_smooth n,
    fun m hm => ⟨Nat.count _ m, Nat.nth_count hm⟩⟩
theorem F35_false : ¬ F35 := fun h => by
  have hP : ∀ p ∈ {p : ℕ | p.Prime}, p.Prime := fun p hp => hp
  obtain ⟨_, hd⟩ := h {p | p.Prime} hP Nat.infinite_setOfPred_prime
  obtain ⟨hmono, hsm, _⟩ := a_enum_primes
  have h2 : partialLcm {p | p.Prime} 2 ∣ partialLcm {p | p.Prime} 0 := hd 0 2 (by norm_num)
  have h0 : partialLcm {p | p.Prime} 0 = 1 := by simp [partialLcm]
  have ha1 : a {p | p.Prime} 1 ∣ partialLcm {p | p.Prime} 2 := Finset.dvd_lcm (by simp)
  have e1 : a {p | p.Prime} 1 = 1 := Nat.dvd_one.mp (h0 ▸ ha1.trans h2)
  have lt := hmono Nat.zero_lt_one
  have pos := (hsm 0).1
  omega
theorem F36_false : ¬ F36 := fun h => by
  have hP : ∀ p ∈ {p : ℕ | p.Prime}, p.Prime := fun p hp => hp
  have hinf := Nat.infinite_setOfPred_prime
  obtain ⟨hmono, hsm, hall⟩ := a_enum_primes
  have h1 : HasPrimeFactorsIn {p | p.Prime} 1 :=
    ⟨one_pos, fun p hp hd => absurd (Nat.dvd_one.mp hd ▸ hp) Nat.not_prime_one⟩
  obtain ⟨n, hn⟩ := hall 1 h1
  have a0 : a {p | p.Prime} 0 = 1 := by
    have := hmono.monotone (Nat.zero_le n)
    have := (hsm 0).1
    omega
  have a1 : 2 ≤ a {p | p.Prime} 1 := by
    have := hmono Nat.zero_lt_one
    omega
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (by omega : a {p | p.Prime} 1 ≠ 1)
  have key := h {p | p.Prime} hP hinf q hq 1
  have e : partialLcm {p | p.Prime} 1 = 1 := by simp [partialLcm, a0]
  rw [e, Nat.factorization_one] at key
  have : 0 < Nat.log q (a {p | p.Prime} 1) :=
    Nat.log_pos hq.one_lt (Nat.le_of_dvd (by omega) hqd)
  simp only [FunLike.coe_zero, Pi.zero_apply] at key
  omega

