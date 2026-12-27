import LeanBoard.Defs.NPComplete

/-!
# Statement: one fast answer to an NP-complete problem is enough for all of NP

Trusted: this file's hash is in `lean/statements.lock`. Proofs go in `LeanBoard/Proofs/`. Known mathematics, a textbook
fact. Stated for this project, with the definitions in `LeanBoard/Defs/PNP.lean`, `LeanBoard/Defs/Reductions.lean` and
`LeanBoard/Defs/NPComplete.lean`, which use the machines with stacks of Mathlib. It does not say whether P and NP are
equal, and it does not say that an NP-complete problem exists.

Prior art (search of 27 December 2026, `research/lean/np-complete-fast-prior-art.md`): known, and formalized before us
in Isabelle (Frank J. Balbach, `NP_complete_imp`, January 2023) and in at least nine Lean projects. One of them,
makedotfun/pvsnp, has all three parts, with the machines of Mathlib as here. Cook's Proposition 1(b) and 1(c) state two
of the parts.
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
    (∀ C ∈ NP, PolyTimeManyOneReduces B C → NPComplete C) := by
  sorry

end ComplexityClasses
