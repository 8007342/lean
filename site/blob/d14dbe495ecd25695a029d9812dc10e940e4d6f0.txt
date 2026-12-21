import LeanBoard.Defs.Erdos269

/-!
If from some point on consecutive members of `P` grow by a factor `1 + ε`, then `∑_{p ∈ P} 1/p < ∞`.

Paper proof. If `P` is finite the indicator has finite support. Otherwise let `q_0 < q_1 < ...` list
the members of `P` that are at least `max X 1`. Then `q_{k+1} ≥ (1 + ε) * q_k`, so `q_k ≥ (1 + ε)^k`
and `∑ 1 / q_k` is dominated by a convergent geometric series. The finitely many smaller members do
not matter.

Mathlib: `summable_of_hasFiniteSupport`, `summable_subtype_iff_indicator`, `Nat.nth_strictMono`,
`Nat.range_nth_of_infinite`, `summable_geometric_of_lt_one`, `Summable.of_nonneg_of_le`,
`Function.Injective.summable_iff`.
-/

namespace Erdos269


theorem summable_of_lacunary (P : Set ℕ) (ε : ℝ) (hε : 0 < ε) (X : ℕ)
    (hlac : ∀ p ∈ P, ∀ p' ∈ P, X ≤ p → p < p' → (1 + ε) * (p : ℝ) ≤ p') :
    Summable (P.indicator fun n : ℕ => (1 : ℝ) / n) := by
  classical
  -- Reduce to the members of `P` that are at least `max X 1`.
  set Y := max X 1 with hY
  set Q : Set ℕ := {p ∈ P | Y ≤ p} with hQ
  have hlacQ : ∀ p ∈ Q, ∀ p' ∈ Q, p < p' → (1 + ε) * (p : ℝ) ≤ p' := by
    intro p hp p' hp' hlt
    exact hlac p hp.1 p' hp'.1 (le_trans (le_max_left _ _) hp.2) hlt
  have hfin : Summable (Q.indicator fun n : ℕ => (1 : ℝ) / n) := by
    by_cases hQf : Q.Finite
    · refine summable_of_ne_finset_zero (s := hQf.toFinset) fun n hn => ?_
      exact Set.indicator_of_notMem (by simpa using hn) _
    have hQi : (Set.ofPred (· ∈ Q)).Infinite := Set.not_finite.1 hQf
    -- growth of the enumeration of `Q`
    have hmemQ : ∀ k, Nat.nth (· ∈ Q) k ∈ Q := fun k => Nat.nth_mem_of_infinite hQi k
    have hgrow : ∀ k, (1 + ε) ^ k ≤ (Nat.nth (· ∈ Q) k : ℝ) := by
      intro k
      induction k with
      | zero =>
        have h1 : 1 ≤ Nat.nth (· ∈ Q) 0 := le_trans (le_max_right _ _) (hmemQ 0).2
        simpa using (Nat.one_le_cast.2 h1 : (1 : ℝ) ≤ _)
      | succ k ih =>
        have h1 := hlacQ _ (hmemQ k) _ (hmemQ (k + 1)) (Nat.nth_strictMono hQi (Nat.lt_succ_self k))
        calc (1 + ε) ^ (k + 1) = (1 + ε) * (1 + ε) ^ k := by ring
          _ ≤ (1 + ε) * (Nat.nth (· ∈ Q) k : ℝ) := by gcongr
          _ ≤ _ := h1
    have hinj : Function.Injective (Nat.nth (· ∈ Q)) := (Nat.nth_strictMono hQi).injective
    have hzero : ∀ x ∉ Set.range (Nat.nth (· ∈ Q)), (Q.indicator fun n : ℕ => (1 : ℝ) / n) x = 0 := by
      intro x hx
      rw [Nat.range_nth_of_infinite hQi] at hx
      exact Set.indicator_of_notMem hx _
    rw [← hinj.summable_iff hzero]
    have hgeo : Summable fun k : ℕ => (1 / (1 + ε)) ^ k :=
      summable_geometric_of_lt_one (by positivity) (by
        rw [div_lt_one (by linarith)]; linarith)
    refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hgeo
    · exact Set.indicator_nonneg (fun n _ => by positivity) _
    · simp only [Function.comp, Set.indicator_of_mem (hmemQ k)]
      have hpos : (0 : ℝ) < (1 + ε) ^ k := by positivity
      rw [one_div_pow, one_div, one_div]
      exact inv_anti₀ hpos (hgrow k)
  have hdiff : ((P \ Q).Finite) := by
    refine (Set.finite_lt_nat Y).subset ?_
    intro n hn
    by_contra hc
    exact hn.2 ⟨hn.1, not_lt.1 hc⟩
  have hP : (P.indicator fun n : ℕ => (1 : ℝ) / n) =
      (Q.indicator fun n : ℕ => (1 : ℝ) / n) + ((P \ Q).indicator fun n : ℕ => (1 : ℝ) / n) := by
    funext n
    by_cases hnP : n ∈ P
    · by_cases hnQ : n ∈ Q
      · simp [Set.indicator, hnP, hnQ]
      · have : n ∈ P \ Q := ⟨hnP, hnQ⟩
        simp [Set.indicator, hnP, hnQ, this]
    · have h1 : n ∉ Q := fun h => hnP h.1
      have h2 : n ∉ P \ Q := fun h => hnP h.1
      simp [Set.indicator, hnP, h1, h2]
  rw [hP]
  refine hfin.add ?_
  refine summable_of_ne_finset_zero (s := hdiff.toFinset) fun n hn => ?_
  exact Set.indicator_of_notMem (by simpa using hn) _

end Erdos269
