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
  sorry

end Erdos269
