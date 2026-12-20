import LeanBoard.Defs.Erdos1084

/-!
# Statement: Erdős 1084, the easy upper bound in the plane

Trusted: this file's hash is in `lean/statements.lock`. Proofs go in `LeanBoard/Proofs/`.

Source: google-deepmind/formal-conjectures, `FormalConjectures/ErdosProblems/1084.lean` at commit
`e688457d92e4b8e29c5b1d9929df72c01d00191a`, Apache-2.0, theorem
`erdos_1084.variants.easy_upper_d2`. Upstream attributes were removed. The problem is at
<https://www.erdosproblems.com/1084>.

A stronger bound, `f 2 n < 3 n - c √n` for `n > 0`, already has a Lean proof registered elsewhere
(PALOMAR-2026-12-13-000011, linked upstream), and this statement follows from it.
-/

namespace Erdos1084

variable {n : ℕ}

/-- It is easy to check that $f_2(n) < 3n$. -/
theorem erdos_1084.variants.easy_upper_d2 (hn : n ≠ 0) : f 2 n < 3 * n := by
  sorry

end Erdos1084
