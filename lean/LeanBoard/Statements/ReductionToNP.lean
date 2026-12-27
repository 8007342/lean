import LeanBoard.Defs.Reductions

/-!
# Statement: what reduces to a problem in NP is in NP

Trusted: this file's hash is in `lean/statements.lock`. Proofs go in `LeanBoard/Proofs/`. Known mathematics, a textbook
step, and others proved it in Lean before us. Stated for this project, with the definitions in
`LeanBoard/Defs/PNP.lean` and `LeanBoard/Defs/Reductions.lean`, which use the machines with stacks of Mathlib. It says
nothing about whether P and NP are equal.
-/

namespace ComplexityClasses

/-- **What reduces to a problem in NP is in NP.** `A` and `B` are yes-or-no questions about strings of bits. Suppose
that one machine turns, in polynomial time, every question `x` of `A` into a question of `B` with the same answer
(`hAB`), and that each yes of `B` can be confirmed in polynomial time with a short extra string, the certificate
(`hB`). Then each yes of `A` can be confirmed in the same way: turn `x` into the question of `B`, and use a certificate
for that. -/
theorem np_of_reduces_to_np {A B : DecisionProblem} (hAB : PolyTimeManyOneReduces A B) (hB : B ∈ NP) : A ∈ NP := by
  sorry

end ComplexityClasses
