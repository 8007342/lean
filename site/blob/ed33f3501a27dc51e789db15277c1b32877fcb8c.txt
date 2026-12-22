import Mathlib

/-!
# Statement: the zeta function has at most `C log T` zeros near height `T`

Trusted: this file's hash is in `lean/statements.lock`. Proofs go in `LeanBoard/Proofs/`.
Classical (see Titchmarsh, The Theory of the Riemann Zeta-Function, chapter 9). Stated for this project, after problem
13 in `openspec/changes/millennium-program/plan.md`, here for the zeros on and to the right of the critical line.
-/

namespace ZetaZeros

/-- One constant `C` works for every height `T ≥ 2`: the zeros `s` of the Riemann zeta function with `1/2 ≤ Re s` and
`|Im s - T| ≤ 1/2` are finite in number, and there are at most `C log T` of them. Each zero is counted once. -/
theorem zeta_zeros_near_height : ∃ C : ℝ, ∀ T : ℝ, 2 ≤ T →
    {s : ℂ | riemannZeta s = 0 ∧ 1 / 2 ≤ s.re ∧ |s.im - T| ≤ 1 / 2}.Finite ∧
      ({s : ℂ | riemannZeta s = 0 ∧ 1 / 2 ≤ s.re ∧ |s.im - T| ≤ 1 / 2}.ncard : ℝ) ≤ C * Real.log T := by
  sorry

end ZetaZeros
