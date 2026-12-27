import Mathlib

/-!
# Statement: infinitely many points with whole-number distances are on one line

Trusted: this file's hash is in `lean/statements.lock`. Proofs go in `LeanBoard/Proofs/`.

Source of the Lean statement: google-deepmind/formal-conjectures,
`FormalConjectures/Wikipedia/ErdosUlamProblem.lean` at commit `e95b32268476da9890c46b093634bdd19b2454d2`, Apache-2.0,
theorem `erdos_ulam_problem.variants.anning_erdos`. The words of the statement are theirs. Upstream attributes were
removed, and the explanation is ours.

Known mathematics: N. H. Anning and P. Erdős, "Integral distances", Bull. Amer. Math. Soc. 51 (1945), 598–600. An
earlier Lean proof is cited upstream, PALOMAR-2026-11-09-000002. We could not open that entry. The proof
behind it is public: https://github.com/zblore/fc-anning-erdos, 7 November 2026. Earlier still is
https://github.com/facebookresearch/atlas-lean, `library/MathlibExt/Geometry/Euclidean/ErdosAnning.lean`, 5 October
2026.
-/

namespace ErdosUlamProblem

/-- **The theorem of Anning and Erdős (1945).** Put infinitely many points in the plane, so that the distance between
any two of them is a whole number. **Then all the points are on one straight line.**

"Infinitely many" is needed: the corners of a triangle with the sides 3, 4 and 5 have whole-number distances and are not
on one line. There are even such sets with as many points as you like, but never with infinitely many. "Whole number" is
needed too: there are infinitely many points on a circle whose distances are all fractions. Our tests prove all this
(`LeanBoard/Anning/Test.lean`).

Why is it true? Take three of the points that are not on one line. For any other point, compare its distance to the
first with its distance to the second, and to the third. The two differences are whole numbers, and they cannot be
large, so there are only finitely many pairs. And at most two points of the plane belong to one pair.

Whether a set of points with fractions as distances can come close to every point of the plane is another question, by
Erdős and Ulam. This theorem does not answer it. -/
theorem erdos_ulam_problem.variants.anning_erdos
    (S : Set (EuclideanSpace ℝ (Fin 2))) (hinf : S.Infinite)
    (hd : ∀ p ∈ S, ∀ q ∈ S, ∃ n : ℤ, dist p q = (n : ℝ)) :
    ∃ a b : EuclideanSpace ℝ (Fin 2), a ≠ b ∧
      S ⊆ {x | ∃ t : ℝ, x = a + t • (b - a)} := by
  sorry

end ErdosUlamProblem
