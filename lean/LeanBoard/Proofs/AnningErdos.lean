import LeanBoard.Anning.Bound

/-!
# Infinitely many points with whole-number distances are on one line

The proof is by Claude (Anthropic), after a plan by Antigravity (Google). It is in `LeanBoard/Anning/Bound.lean`, with
more than is asked here: if three of the points are not on one line, and the second and third are at the distances `a`
and `b` from the first, there are at most `2 (2a + 1) (2b + 1)` points (`card_le`). No curves are needed, only two
linear equations and one quadratic equation. The words of the statement are from google-deepmind/formal-conjectures. An
earlier Lean proof is cited there, PALOMAR-2026-11-09-000002. We could not open that entry. The proof behind it is public,
`zblore/fc-anning-erdos` of 7 November 2026, by the same idea. We read it only after ours was written.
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
      S ⊆ {x | ∃ t : ℝ, x = a + t • (b - a)} :=
  LeanBoard.Anning.on_a_line hinf hd

end ErdosUlamProblem
