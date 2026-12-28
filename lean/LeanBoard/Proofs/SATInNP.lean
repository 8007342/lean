import LeanBoard.Defs.SAT
import LeanBoard.PNP.SATCheck

/-!
# SAT is in NP

The proof is in `LeanBoard/PNP/`. `SATCheck.lean` splits the question in two: "is this string the code of a formula?"
is in P, and "is there a list of true variables that makes every clause true?" is in NP. The second needs a machine
that puts the values into the formula; it is in `SATLookup.lean`. NP is closed under "and" (`Intersection.lean`).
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
theorem sat_mem_np : SAT ∈ NP :=
  SAT_eq ▸ NP_inter (p_in_np isCode_mem_P) hasCertificate_mem_NP

end ComplexityClasses
