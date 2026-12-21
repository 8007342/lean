import LeanBoard.Defs.Johnson

/-!
# Statement: Erdős 835, the known cases 3 ≤ k ≤ 8

Trusted: this file's hash is in `lean/statements.lock`. Proofs go in `LeanBoard/Proofs/`.
Source: google-deepmind/formal-conjectures, `FormalConjectures/ErdosProblems/835.lean` at commit
`e688457d92e4b8e29c5b1d9929df72c01d00191a`, Apache-2.0.
-/

open SimpleGraph

namespace Erdos835

/-- For $3 \leq k \leq 8$, the chromatic number of $J(2k, k)$ is greater than $k+1$. -/
theorem johnsonGraph_2k_k_chromaticNumber_known_cases (k : ℕ) (hk : 3 ≤ k) (hk' : k ≤ 8) :
    J(2 * k, k).chromaticNumber > k + 1 := by
  sorry

end Erdos835
