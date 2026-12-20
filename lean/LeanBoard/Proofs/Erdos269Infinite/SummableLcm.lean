import LeanBoard.Defs.Erdos269
import LeanBoard.Proofs.Erdos269Infinite.Enum
import LeanBoard.Proofs.Erdos269Infinite.PartialLcm
import LeanBoard.Proofs.Erdos269Infinite.TailLcmTwo

/-!
The series converges.

Paper proof. Choose three elements `r < s < p` of the infinite set `P`, and `N` with `a_N = p`. By
`tail_lcm_two`, `1 / L_{N+1+j} ≤ r * s * p / (L_N * a_{N+j} ^ 2)`, and `a_{N+j} ≥ N + j ≥ j`; better,
`a_{N+j} ≥ j + 1`, since `a` is strictly increasing with `a_0 ≥ 1`. Compare with `∑ 1/(j+1)^2`, then
drop the first `N + 1` terms.

Mathlib: `Set.Infinite.exists_gt`, `Summable.of_nonneg_of_le`, `summable_nat_add_iff`,
`Real.summable_one_div_nat_pow`, `Summable.mul_left`, `StrictMono.le_apply`.
-/

namespace Erdos269

theorem summable_partialLcm (P : Set ℕ) (h : ∀ p ∈ P, p.Prime) (h_inf : P.Infinite) :
    Summable fun n => (1 : ℝ) / (partialLcm P n) := by
  sorry

end Erdos269
