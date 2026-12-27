import LeanBoard.Defs.PNP
import LeanBoard.PNP.Intersection
import LeanBoard.PNP.Union

/-!
# NP is closed under "or" and "and"

"Or" is by Antigravity (Google), in `LeanBoard/PNP/Union.lean`: one machine that holds the two checkers, reads the
first bit of the certificate, and runs the checker that it names. "And" is by Claude (Anthropic), in
`LeanBoard/PNP/Intersection.lean`: the pair is written as one word, and P is closed under "and". Claude also attacked
the proof for "or"; the hostile tests are in `LeanBoard/PNP/UnionAttack.lean`.
-/

namespace ComplexityClasses

/-- **NP is closed under "or" and "and".** `A` and `B` are yes-or-no questions about strings of bits. Suppose that each
yes of `A`, and each yes of `B`, can be confirmed in polynomial time with a short extra string, the certificate. **Then
the same holds for the question "does `A` or `B` say yes?" and for the question "do `A` and `B` both say yes?".** Here
"or" is the ordinary one: it is also a yes if both say yes. In Lean, `||` is "or" and `&&` is "and".

For "or", the certificate begins with one more bit, which says whose certificate follows. For "and", it holds both
certificates. Each certificate is cut to the length that its own question allows, so that one that is too long tricks
nobody.

This is a fact from the textbooks. It says nothing about whether P and NP are equal. For P the same is true
(`P_union` and `P_inter` in `LeanBoard/PNP/Intersection.lean`). P is also closed under "not": turn the answer round.
Whether NP is closed under "not" is not known. -/
theorem np_union_inter {A B : DecisionProblem} (hA : A ∈ NP) (hB : B ∈ NP) :
    (fun x => A x || B x) ∈ NP ∧ (fun x => A x && B x) ∈ NP :=
  ⟨NP_union hA hB, NP_inter hA hB⟩

end ComplexityClasses
