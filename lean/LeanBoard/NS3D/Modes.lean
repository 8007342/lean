import Mathlib
import LeanBoard.NS3D.Defs

/-!
# M10a: Smooth time-dependent 3D scalar Fourier modes on `[0, T]`

Shared definitions for steps M10 and M11 of `plan/ns-next.md`.
-/

open MeasureTheory Set Filter Topology Complex
open scoped BigOperators ContDiff Laplacian

namespace LeanBoard.NS3D

/-- The 3D plane wave `e^{2πi k · x}`. -/
noncomputable def wave3 (k : Freq3) (x : ClayNavierStokes.Space 3) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I *
    ((k 0 : ℂ) * (x 0 : ℂ) + (k 1 : ℂ) * (x 1 : ℂ) + (k 2 : ℂ) * (x 2 : ℂ)))

/-- The scalar function on `ℝ³` with Fourier coefficients `a`. -/
noncomputable def evalScalar3 (a : ScalarMode3) (x : ClayNavierStokes.Space 3) : ℂ :=
  ∑' k : Freq3, a k * wave3 k x

/-- 3D scalar Fourier coefficients that decay faster than every polynomial power of `1 + |k|²`. -/
def RapidScalar3 (a : ScalarMode3) : Prop :=
  ∀ m : ℕ, ∃ M : ℝ, ∀ k : Freq3, sobolevWeight3 k ^ m * ‖a k‖ ≤ M

/-- 3D scalar Fourier coefficients smooth in time on `[0, T]`, with every time derivative
rapidly decaying uniformly on `[0, T]`. -/
structure SmoothModes3 (T : ℝ) (a : ℝ → ScalarMode3) : Prop where
  contDiffOn : ∀ k : Freq3, ContDiffOn ℝ ∞ (fun τ => a τ k) (Icc 0 T)
  bound : ∀ j m : ℕ, ∃ M : ℝ, ∀ t ∈ Icc 0 T, ∀ k : Freq3,
    sobolevWeight3 k ^ m * ‖iteratedDerivWithin j (fun τ => a τ k) (Icc 0 T) t‖ ≤ M

/-- Fourier coefficients of the spatial partial derivative in direction `j : Fin 3`. -/
noncomputable def diffMode3 (j : Fin 3) (a : ScalarMode3) : ScalarMode3 :=
  fun k => 2 * Real.pi * Complex.I * (k j : ℂ) * a k

/-- Fourier coefficients of the time derivative within `[0, T]`. -/
noncomputable def dtMode3 (T : ℝ) (a : ℝ → ScalarMode3) : ℝ → ScalarMode3 :=
  fun t k => derivWithin (fun τ => a τ k) (Icc 0 T) t

end LeanBoard.NS3D
