import LeanBoard.Defs.NPComplete
import LeanBoard.PNP.ClosureHardness
import LeanBoard.PNP.Inclusion

/-!
# One fast answer to an NP-complete problem is enough for all of NP

The proof only puts parts from `LeanBoard/PNP/` together. For the first part: a problem in NP reduces to `B`, and what
reduces to a problem in P is in P (`Composition.lean`); P lies in NP (`Inclusion.lean`). The second part needs that NP
is closed under reductions (`ClosureNP.lean`), and the third that two reductions in a row are a reduction.
-/

namespace ComplexityClasses

/-- **If one NP-complete problem has a fast answer, then every problem in NP has one.** `B` is a yes-or-no question
about strings of bits. "Fast" means: one machine answers it in polynomial time, so `B` is in P. In NP are the questions
for which each yes can be confirmed in polynomial time with a short extra string. `B` is NP-complete (`hB`): it is in
NP, and every question in NP can be turned, in polynomial time, into a question of `B` with the same answer. Then:

1. `B` has a fast answer exactly when P and NP are equal, that is, when every problem in NP has a fast answer.
2. The problems in NP are exactly those that reduce to `B`.
3. If `B` reduces to a problem `C` in NP, then `C` is NP-complete too. So all of this holds for `C` as well.

This is a fact from the textbooks, and it says "if". It does not say whether `B` has a fast answer, and it does not say
whether P and NP are equal: nobody knows. That an NP-complete problem exists is the theorem of Cook and Levin, which is
not proved here. The three parts speak about any such problem, without giving one. -/
theorem np_complete_fast {B : DecisionProblem} (hB : NPComplete B) :
    (B ∈ P ↔ P = NP) ∧
    (∀ A : DecisionProblem, A ∈ NP ↔ PolyTimeManyOneReduces A B) ∧
    (∀ C ∈ NP, PolyTimeManyOneReduces B C → NPComplete C) :=
  ⟨⟨fun hP => p_in_np.antisymm fun A hA => P_of_reduces_to_P (hB.2 A hA) hP, fun h => h ▸ hB.1⟩,
    fun _ => hB.mem_NP_iff, fun _ hC hBC => hB.of_reduces hBC hC⟩

end ComplexityClasses
