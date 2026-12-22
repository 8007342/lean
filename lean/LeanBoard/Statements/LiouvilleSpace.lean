import Mathlib

/-!
# Statement: Liouville's theorem for harmonic functions on `n`-dimensional space

Trusted: this file's hash is in `lean/statements.lock`. Proofs go in `LeanBoard/Proofs/`.
Classical. Stated for this project (problem 8 in `openspec/changes/millennium-program/plan.md`). Mathlib has the case of
the plane. The function is assumed to be smooth; that harmonic functions always are is another theorem.
-/

open ContDiff
open scoped Laplacian

namespace LiouvilleSpace

/-- A smooth function on `n`-dimensional space whose Laplacian is 0 everywhere, and which is bounded, is constant. -/
theorem liouville_space {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ ∞ f) (hΔ : ∀ x, Δ f x = 0)
    (hb : ∃ M, ∀ x, |f x| ≤ M) : ∀ x y, f x = f y := by
  sorry

end LiouvilleSpace
