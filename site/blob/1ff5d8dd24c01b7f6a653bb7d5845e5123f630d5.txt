import Mathlib

namespace Mertens

open Finset ArithmeticFunction in
lemma log_fact (N : ℕ) : ∑ n ∈ Ioc 0 N, Real.log n = ∑ d ∈ Ioc 0 N, vonMangoldt d * ((N / d : ℕ) : ℝ) := by
  rw [← sum_Ioc_mul_zeta_eq_sum]
  simp [vonMangoldt_mul_zeta, log_apply]

open Finset ArithmeticFunction in
lemma nonprime_bound : ∃ K : ℝ, ∀ N : ℕ,
    ∑ n ∈ Ioc 0 N, (if n.Prime then 0 else vonMangoldt n) / (n : ℝ) ≤ K := by
  have h := vonMangoldt.summable_residueClass_non_primes_div (q := 1) 0
  have e : ∀ n, vonMangoldt.residueClass (0 : ZMod 1) n = vonMangoldt n := fun n => by
    simp [vonMangoldt.residueClass, Set.indicator, eq_iff_true_of_subsingleton]
  simp only [e] at h
  refine ⟨_, fun N => h.sum_le_tsum _ fun n _ => ?_⟩
  split_ifs
  · simp
  · exact div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg n)

/-- The sum of `log p / p` over the primes `p ≤ x` differs from `log x` by at most a constant, for all `x ≥ 1`. -/
theorem mertens_first : ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
    |∑ p ∈ Finset.Ioc 0 ⌊x⌋₊ with p.Prime, Real.log p / p - Real.log x| ≤ C := by
  obtain ⟨K, hK⟩ := nonprime_bound
  refine ⟨Real.log 4 + 5 + Real.log 2 + K, fun x hx => ?_⟩
  have hN : 1 ≤ ⌊x⌋₊ := (Nat.one_le_floor_iff x).2 hx
  have h1 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have h2 : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
  have hpsi := Chebyshev.psi_le_const_mul_self (x := (⌊x⌋₊ : ℝ)) (Nat.cast_nonneg _)
  rw [Chebyshev.psi, Nat.floor_natCast] at hpsi
  generalize ⌊x⌋₊ = N at *
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hl1 : Real.log N ≤ Real.log x := Real.log_le_log (by linarith) h1
  have hl2 : Real.log x ≤ Real.log 2 + Real.log N := by
    rw [← Real.log_mul (by norm_num) (by linarith)]
    exact Real.log_le_log (by linarith) (by linarith)
  have hf := log_fact N
  have hlow := Real.le_sum_log_nat N
  have hup : ∑ n ∈ Finset.Ioc 0 N, Real.log n ≤ N * Real.log N := by
    have := Finset.sum_le_card_nsmul (Finset.Ioc 0 N) (fun n : ℕ => Real.log n) (Real.log N)
      fun n hn => by
        rw [Finset.mem_Ioc] at hn
        exact Real.log_le_log (by exact_mod_cast hn.1) (by exact_mod_cast hn.2)
    simpa using this
  set S := ∑ d ∈ Finset.Ioc 0 N, ArithmeticFunction.vonMangoldt d / (d : ℝ) with hS
  have hA : ∑ n ∈ Finset.Ioc 0 N, Real.log n ≤ N * S := by
    rw [hf, hS, Finset.mul_sum]
    refine Finset.sum_le_sum fun d _ => ?_
    calc _ ≤ ArithmeticFunction.vonMangoldt d * ((N : ℝ) / d) :=
          mul_le_mul_of_nonneg_left Nat.cast_div_le ArithmeticFunction.vonMangoldt_nonneg
      _ = _ := by ring
  have hB : N * S ≤ ∑ n ∈ Finset.Ioc 0 N, Real.log n
      + ∑ d ∈ Finset.Ioc 0 N, ArithmeticFunction.vonMangoldt d := by
    rw [hf, hS, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun d _ => ?_
    have h3 : (N : ℝ) / d ≤ ((N / d : ℕ) : ℝ) + 1 := by
      rw [← Nat.floor_div_eq_div (K := ℝ)]
      exact (Nat.lt_floor_add_one _).le
    calc _ = ArithmeticFunction.vonMangoldt d * ((N : ℝ) / d) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 ArithmeticFunction.vonMangoldt_nonneg
      _ = _ := by ring
  have hS1 : Real.log N - 1 ≤ S := by
    refine le_of_mul_le_mul_left (a := (N : ℝ)) ?_ (by linarith)
    linarith
  have hS2 : S ≤ Real.log N + (Real.log 4 + 4) := by
    refine le_of_mul_le_mul_left (a := (N : ℝ)) ?_ (by linarith)
    linarith
  have hsplit : S = ∑ p ∈ Finset.Ioc 0 N with p.Prime, Real.log p / p +
      ∑ n ∈ Finset.Ioc 0 N, (if n.Prime then 0 else ArithmeticFunction.vonMangoldt n) / (n : ℝ) := by
    rw [hS, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs with hp
    · simp [ArithmeticFunction.vonMangoldt_apply_prime hp]
    · simp
  have hR0 : 0 ≤ ∑ n ∈ Finset.Ioc 0 N,
      (if n.Prime then 0 else ArithmeticFunction.vonMangoldt n) / (n : ℝ) :=
    Finset.sum_nonneg fun n _ => by
      split_ifs
      · simp
      · exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg n)
  have hR := hK N
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have h5 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rw [abs_le]
  constructor <;> linarith

end Mertens
