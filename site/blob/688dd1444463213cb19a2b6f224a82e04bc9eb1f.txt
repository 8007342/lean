import Mathlib

/-!
# Statement: the Loomis–Whitney inequality in space, for functions

Trusted: this file's hash is in `lean/statements.lock`. Proofs go in `LeanBoard/Proofs/`.
L. H. Loomis and H. Whitney, 1949. Stated for this project (problem 7 in
`openspec/changes/millennium-program/plan.md`).
-/

open MeasureTheory Function
open scoped ENNReal

namespace LoomisWhitney

/-- Three functions of two variables each, with values in `[0, ∞]`. The square of the integral over space of
`f(x, y) g(y, z) h(x, z)` is at most the product of the three plane integrals of the squares. -/
theorem loomis_whitney {f g h : ℝ → ℝ → ℝ≥0∞} (hf : Measurable (uncurry f)) (hg : Measurable (uncurry g))
    (hh : Measurable (uncurry h)) :
    (∫⁻ x, ∫⁻ y, ∫⁻ z, f x y * g y z * h x z) ^ 2 ≤
      (∫⁻ x, ∫⁻ y, f x y ^ 2) * (∫⁻ y, ∫⁻ z, g y z ^ 2) * ∫⁻ x, ∫⁻ z, h x z ^ 2 := by
  sorry

end LoomisWhitney
