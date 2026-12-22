import Mathlib

/-!
# Statement: a smooth function whose derivatives all converge at the end extends smoothly

Trusted: this file's hash is in `lean/statements.lock`. Proofs go in `LeanBoard/Proofs/`.
A classical consequence of Borel's lemma, stated for this project (problem 9 in
`openspec/changes/millennium-program/plan.md`, there with the end at time 1).
-/

open Filter Topology ContDiff Set

namespace SmoothExtension

/-- Let `f` be smooth before `a`, with values in a complete space, and let every derivative of `f` converge as `x`
tends to `a` from below. Then some function that is smooth on the whole line equals `f` before `a`. -/
theorem smooth_extension {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {f : ℝ → F} {a : ℝ}
    (hf : ContDiffOn ℝ ∞ f (Iio a)) (h : ∀ k : ℕ, ∃ l, Tendsto (iteratedDeriv k f) (𝓝[<] a) (𝓝 l)) :
    ∃ g : ℝ → F, ContDiff ℝ ∞ g ∧ EqOn g f (Iio a) := by
  sorry

end SmoothExtension
