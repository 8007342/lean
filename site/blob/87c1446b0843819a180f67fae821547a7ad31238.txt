import LeanBoard.Defs.PNP

/-!
# Statement: P is contained in NP

Trusted: this file's hash is in `lean/statements.lock`. Proofs go in `LeanBoard/Proofs/`.
Known mathematics, and the easy part: it is known since the classes were defined. Stated for this project, with the definitions
in `LeanBoard/Defs/PNP.lean`, which use the machines with stacks of Mathlib. It is a test of these definitions.
This is not the prize problem, which asks whether P and NP are equal.
-/

namespace ComplexityClasses

/-- **P is contained in NP.** If one machine answers a yes-or-no question about strings of bits in polynomial time, then its
yes-answers can be checked in polynomial time with a certificate: the empty one is enough. This is the easy inclusion. It does
not say whether P and NP are equal. -/
theorem P_subset_NP : P ⊆ NP := by
  sorry

end ComplexityClasses
