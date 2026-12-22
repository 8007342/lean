import Mathlib

/-!
# Statement: the Pólya–Vinogradov inequality for primitive characters

Trusted: this file's hash is in `lean/statements.lock`. Proofs go in `LeanBoard/Proofs/`.
G. Pólya and I. M. Vinogradov, 1918, with an unspecified constant. Stated for this project (problem 12 in
`openspec/changes/millennium-program/plan.md`).
-/

namespace PolyaVinogradov

/-- One constant `C` works for every modulus `q > 1`, every primitive Dirichlet character `χ` modulo `q` and every
interval: the sum of `χ n` for `M ≤ n < N` has absolute value at most `C √q log q`. -/
theorem polya_vinogradov : ∃ C : ℝ, ∀ (q : ℕ) (χ : DirichletCharacter ℂ q), 1 < q → χ.IsPrimitive →
    ∀ M N : ℕ, ‖∑ n ∈ Finset.Ico M N, χ (n : ZMod q)‖ ≤ C * √q * Real.log q := by
  sorry

end PolyaVinogradov
