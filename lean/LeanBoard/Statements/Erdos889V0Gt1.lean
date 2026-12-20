import LeanBoard.Defs.Erdos889

/-!
# Statement: Erdős 889, the lower bound v₀(n) > 1

Trusted: this file's hash is in `lean/statements.lock`. Proofs go in `LeanBoard/Proofs/`.
Source: google-deepmind/formal-conjectures, `FormalConjectures/ErdosProblems/889.lean` at commit
`e688457d92e4b8e29c5b1d9929df72c01d00191a`, Apache-2.0.
-/

namespace Erdos889

/-- $v_0(n) > 1$ for all $n$ except $n$ = 0, 1, 2, 3, 4, 7, 8, 16 -/
theorem erdos_889.variants.v0_gt_1 :
    ∀ n : ℕ, n ∉ ({0, 1, 2, 3, 4, 7, 8, 16} : Finset ℕ) → 1 < v₀ n := by
  sorry

end Erdos889
