import LeanBoard.Defs.Johnson

open SimpleGraph

namespace Erdos835

/-- For $3 \leq k \leq 8$, the chromatic number of $J(2k, k)$ is greater than $k+1$. -/
theorem johnsonGraph_2k_k_chromaticNumber_known_cases (k : ℕ) (hk : 3 ≤ k) (hk' : k ≤ 8) :
    J(2 * k, k).chromaticNumber > k + 1 := by
  sorry

end Erdos835
