import LeanBoard.Defs.Erdos269

namespace Erdos269

/-- If the set of primes $P$ is infinite, the sum is irrational. -/
theorem erdos_269.variants.infinite (P : Set ℕ) (h : ∀ p ∈ P, p.Prime) (h_inf : P.Infinite) :
    Irrational (series P) := by
  sorry

end Erdos269
