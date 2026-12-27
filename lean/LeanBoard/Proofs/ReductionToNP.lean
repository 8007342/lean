import LeanBoard.Defs.Reductions
import LeanBoard.PNP.ClosureNP

/-!
# What reduces to a problem in NP is in NP

The proof is in `LeanBoard/PNP/`. `ClosureNP.lean` puts four machines in a row: `FirstWord.lean` applies the reduction
and keeps the certificate, `Counting.lean` counts to the longest length that a certificate may have, `Trim.lean` cuts
the certificate to that length, and the checker of `B` comes last. `Composition.lean` joins them. Others proved this
before us: `np_of_reduces` in open-math-agents, see `research/lean/composition-prior-art.md`.
-/

namespace ComplexityClasses

/-- **What reduces to a problem in NP is in NP.** `A` and `B` are yes-or-no questions about strings of bits. Suppose
that one machine turns, in polynomial time, every question `x` of `A` into a question of `B` with the same answer
(`hAB`), and that each yes of `B` can be confirmed in polynomial time with a short extra string, the certificate
(`hB`). Then each yes of `A` can be confirmed in the same way: turn `x` into the question of `B`, and use a certificate
for that. -/
theorem np_of_reduces_to_np {A B : DecisionProblem} (hAB : PolyTimeManyOneReduces A B) (hB : B ∈ NP) : A ∈ NP :=
  NP_of_reduces_to_NP hAB hB

end ComplexityClasses
