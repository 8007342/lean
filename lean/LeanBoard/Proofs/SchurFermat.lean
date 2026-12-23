import LeanBoard.Proofs.SchurFermat.Ramsey
import LeanBoard.Proofs.SchurFermat.Cosets

namespace SchurFermat

/-- For every `n ≥ 1` there is `N` such that for every prime `p > N` there are nonzero
`x y z : ZMod p` with `x ^ n + y ^ n = z ^ n`. -/
theorem exists_nonzero_fermat_mod_prime (n : ℕ) (hn : 1 ≤ n) :
    ∃ N : ℕ, ∀ p : ℕ, p.Prime → N < p →
      ∃ x y z : ZMod p, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ x ^ n + y ^ n = z ^ n := by
  refine ⟨ramseyBound n, fun p hp hNp => ?_⟩
  haveI := Fact.mk hp
  exact fermat_of_triangleRamsey hn (triangleRamsey_ramseyBound n) hNp

end SchurFermat
