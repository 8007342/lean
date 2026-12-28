import LeanBoard.Defs.SAT

/-!
# Statement: SAT is in NP

Trusted: this file's hash is in `lean/statements.lock`. Proofs go in `LeanBoard/Proofs/`. Known mathematics, a textbook
fact, and the easy half of the theorem of Cook and Levin. Stated for this project, with the definitions in
`LeanBoard/Defs/PNP.lean` and `LeanBoard/Defs/SAT.lean`, which use the machines with stacks of Mathlib.
-/

namespace ComplexityClasses

/-- **SAT is in NP.** SAT asks whether a formula can be made true by choosing true or false for each of its variables.
The theorem says that each yes can be confirmed in polynomial time with a short extra string. That string tells which
variables are true; then one machine puts these values into the formula and checks every clause.

The formula is an "and" of clauses, each an "or" of variables and opposites of variables, written as a string of bits as
`LeanBoard/Defs/SAT.lean` explains. A string that is no formula gets the answer no.

This is the easy half of the theorem of Cook and Levin. The other half, that every problem in NP reduces to SAT, is not
stated or proved here. The theorem does not say that such a choice can be found fast, and it does not say whether P and
NP are equal. -/
theorem sat_mem_np : SAT ∈ NP := by
  sorry

end ComplexityClasses
