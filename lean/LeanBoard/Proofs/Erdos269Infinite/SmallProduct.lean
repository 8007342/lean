import LeanBoard.Defs.Erdos269

/-!
If `∑_{p ∈ P} 1/p < ∞`, finitely many primes outside `P` make `∏ (1 - 1/q)` as small as we like.

Paper proof. The sum of `1/q` over all primes diverges, so it diverges over the primes outside `P`
(the difference is dominated by the convergent sum over `P`). Pick a finite set `F` of those with
`∑ q ∈ F, 1/q > log (1/δ)`. As `0 ≤ 1 - 1/q ≤ exp (-1/q)`, the product is at most
`exp (-∑ 1/q) < δ`.

Mathlib: `not_summable_one_div_on_primes`, `summable_of_sum_le`, `Summable.add`,
`Summable.of_nonneg_of_le`, `Real.one_sub_le_exp_neg`, `Finset.prod_le_prod`, `Real.exp_sum`,
`Real.exp_log`.
-/

namespace Erdos269


theorem exists_small_product (P : Set ℕ)
    (hsum : Summable (P.indicator fun n : ℕ => (1 : ℝ) / n)) (δ : ℝ) (hδ : 0 < δ) :
    ∃ F : Finset ℕ, (∀ q ∈ F, q.Prime ∧ q ∉ P) ∧ ∏ q ∈ F, (1 - 1 / (q : ℝ)) < δ := by
  classical
  set R : Set ℕ := {p | p.Prime ∧ p ∉ P} with hR
  -- the reciprocal sum over primes outside `P` diverges
  have hns : ¬ Summable (R.indicator fun n : ℕ => (1 : ℝ) / n) := by
    intro hR'
    apply not_summable_one_div_on_primes
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) (hR'.add hsum)
    · exact Set.indicator_nonneg (fun m _ => by positivity) _
    · by_cases h1 : n ∈ {p : ℕ | p.Prime}
      · by_cases h2 : n ∈ P
        · have : n ∈ P := h2
          have h3 : n ∉ R := fun h => h.2 h2
          simp only [Set.indicator_of_mem h1, Set.indicator_of_mem h2, Set.indicator_of_notMem h3]
          simp
        · have h3 : n ∈ R := ⟨h1, h2⟩
          simp only [Set.indicator_of_mem h1, Set.indicator_of_mem h3]
          have : (0 : ℝ) ≤ P.indicator (fun n : ℕ => (1 : ℝ) / n) n :=
            Set.indicator_nonneg (fun m _ => by positivity) _
          linarith
      · rw [Set.indicator_of_notMem h1]
        have h4 : (0 : ℝ) ≤ (R.indicator fun n : ℕ => (1 : ℝ) / n) n :=
          Set.indicator_nonneg (fun m _ => by positivity) _
        have h5 : (0 : ℝ) ≤ P.indicator (fun n : ℕ => (1 : ℝ) / n) n :=
          Set.indicator_nonneg (fun m _ => by positivity) _
        linarith
  -- so some finite set of such primes has `∑ 1/q > log (1/δ)`
  have hF : ∃ F : Finset ℕ, (∀ q ∈ F, q.Prime ∧ q ∉ P) ∧ Real.log (1 / δ) < ∑ q ∈ F, 1 / (q : ℝ) := by
    by_contra hc
    push Not at hc
    apply hns
    refine summable_of_sum_le (c := Real.log (1 / δ)) (fun n => ?_) (fun u => ?_)
    · exact Set.indicator_nonneg (fun m _ => by positivity) _
    · have hu : ∑ x ∈ u, (R.indicator fun n : ℕ => (1 : ℝ) / n) x =
          ∑ q ∈ u.filter (· ∈ R), 1 / (q : ℝ) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : x ∈ R <;> simp [hx]
      rw [hu]
      exact hc _ (fun q hq => (Finset.mem_filter.1 hq |>.2))
  obtain ⟨F, hFR, hFsum⟩ := hF
  -- `∏ (1 - 1/q) ≤ exp (-∑ 1/q) < δ`
  have hprod : ∏ q ∈ F, (1 - 1 / (q : ℝ)) ≤ Real.exp (-∑ q ∈ F, 1 / (q : ℝ)) := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    apply Finset.prod_le_prod₀
    · intro q hq
      have h2 : (2 : ℝ) ≤ q := by exact_mod_cast (hFR q hq).1.two_le
      have : 1 / (q : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
    · intro q hq
      have := Real.one_sub_le_exp_neg (1 / (q : ℝ))
      simpa using this
  refine ⟨F, hFR, hprod.trans_lt ?_⟩
  calc Real.exp (-∑ q ∈ F, 1 / (q : ℝ)) < Real.exp (-Real.log (1 / δ)) :=
        Real.exp_lt_exp.2 (by linarith)
    _ = δ := by rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp

end Erdos269
