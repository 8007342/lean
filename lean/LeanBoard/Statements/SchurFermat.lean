import Mathlib

/-!
# Statement: Schur's theorem (1916), Fermat's equation has nonzero solutions modulo every large prime

Trusted: this file's hash is in `lean/statements.lock`. Proofs go in `LeanBoard/Proofs/`.
I. Schur, "Über die Kongruenz xᵐ + yᵐ ≡ zᵐ (mod p)", Jahresbericht der DMV 25 (1916), 114–117.
For every exponent `n ≥ 1` there is a bound `N` such that for every prime `p > N` the congruence
`xⁿ + yⁿ ≡ zⁿ (mod p)` has a solution with `p ∤ xyz`. So no argument by remainders modulo primes alone
can prove Fermat's Last Theorem. Stated for this project (`research/lean/schur-barrier.md`).
-/

namespace SchurFermat

/-- For every `n ≥ 1` there is `N` such that for every prime `p > N` there are nonzero
`x y z : ZMod p` with `x ^ n + y ^ n = z ^ n`. -/
theorem exists_nonzero_fermat_mod_prime (n : ℕ) (hn : 1 ≤ n) :
    ∃ N : ℕ, ∀ p : ℕ, p.Prime → N < p →
      ∃ x y z : ZMod p, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ x ^ n + y ^ n = z ^ n := by
  sorry

end SchurFermat
