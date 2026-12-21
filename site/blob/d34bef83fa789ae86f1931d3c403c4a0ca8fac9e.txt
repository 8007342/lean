import LeanBoard.Defs.Erdos269

/-!
# Statement: Erdős 269, the case of infinitely many primes

Trusted: this file's hash is in `lean/statements.lock`. Proofs go in `LeanBoard/Proofs/`.
Source: google-deepmind/formal-conjectures, `FormalConjectures/ErdosProblems/269.lean` at commit
`e688457d92e4b8e29c5b1d9929df72c01d00191a`, Apache-2.0.
-/

namespace Erdos269

/-- If the set of primes $P$ is infinite, the sum is irrational. -/
theorem erdos_269.variants.infinite (P : Set ℕ) (h : ∀ p ∈ P, p.Prime) (h_inf : P.Infinite) :
    Irrational (series P) := by
  sorry

end Erdos269
