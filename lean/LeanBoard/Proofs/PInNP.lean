import LeanBoard.Defs.PNP
import LeanBoard.PNP.Inclusion

/-!
# P is contained in NP

The proof is in `LeanBoard/PNP/`: `Wrapper.lean` builds a machine that skips the certificate and then runs the old one, and counts
its steps. `Inclusion.lean` draws the conclusion.
-/

namespace ComplexityClasses

/-- **P is contained in NP.** If one machine answers a yes-or-no question about strings of bits in polynomial time, then its
yes-answers can be checked in polynomial time with a certificate: the empty one is enough. This is the easy inclusion. It does
not say whether P and NP are equal. -/
theorem P_subset_NP : P ⊆ NP :=
  p_in_np

end ComplexityClasses
