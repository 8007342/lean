import Mathlib

/-!
# Statement: Sperner's lemma for any triangulated simplex

Trusted: this file's hash is in `lean/statements.lock`. Proofs go in `LeanBoard/Proofs/`.
E. Sperner, 1928. Stated for this project (statement C in `plan/sperner.md`).
-/

namespace Sperner

/-- Cut a simplex with corners `v 0, …, v n` into finitely many smaller simplices. Give each vertex the number of a corner,
but never the number of a corner whose opposite facet contains the vertex. Then the number of small simplices whose vertices
have all `n + 1` numbers is odd. -/
theorem sperner {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (v : Fin (n + 1) → E) (hv : AffineIndependent ℝ v)
    (K : Geometry.SimplicialComplex ℝ E)
    (hK : K.space = convexHull ℝ (Set.range v)) (hfin : K.faces.Finite)
    (c : E → Fin (n + 1))
    (hc : ∀ x ∈ K.vertices, x ∉ convexHull ℝ (v '' {c x}ᶜ)) :
    Odd {s ∈ K.faces | Set.SurjOn c s Set.univ}.ncard := by
  sorry

end Sperner
