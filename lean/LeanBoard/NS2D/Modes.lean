import Mathlib
import LeanBoard.NS2D.Defs

/-! Scalar Fourier modes that depend smoothly on time: shared definitions for steps L13 and L14 of `plan/ns-2d.md`. -/

open MeasureTheory Set Filter Topology Complex
open scoped BigOperators ContDiff Laplacian

namespace LeanBoard.NS2D

/-- The wave `e^{2πi k · x}`. -/
noncomputable def wave (k : Freq) (x : ClayNavierStokes.Space 2) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((k 0 : ℂ) * (x 0 : ℂ) + (k 1 : ℂ) * (x 1 : ℂ)))

/-- The function with the Fourier coefficients `a`. -/
noncomputable def evalScalar (a : ScalarMode) (x : ClayNavierStokes.Space 2) : ℂ :=
  ∑' k : Freq, a k * wave k x

/-- Coefficients that decay faster than every power. -/
def RapidScalar (a : ScalarMode) : Prop :=
  ∀ m : ℕ, ∃ M : ℝ, ∀ k, sobolevWeight k ^ m * ‖a k‖ ≤ M

/-- Coefficients that are smooth in time on `[0, ∞)`, with every time derivative rapidly decaying, uniformly on `[0, T]`. -/
structure SmoothModes (a : ℝ → ScalarMode) : Prop where
  contDiffOn : ∀ k, ContDiffOn ℝ ∞ (fun τ => a τ k) (Ici 0)
  bound : ∀ j m : ℕ, ∀ T ≥ 0, ∃ M : ℝ, ∀ t ∈ Icc 0 T, ∀ k,
    sobolevWeight k ^ m * ‖iteratedDerivWithin j (fun τ => a τ k) (Ici 0) t‖ ≤ M

/-- The coefficients of the derivative in direction `j`. -/
noncomputable def diffMode (j : Fin 2) (a : ScalarMode) : ScalarMode :=
  fun k => 2 * Real.pi * Complex.I * (k j : ℂ) * a k

/-- The coefficients of the time derivative. -/
noncomputable def dtMode (a : ℝ → ScalarMode) : ℝ → ScalarMode :=
  fun t k => derivWithin (fun τ => a τ k) (Ici 0) t

end LeanBoard.NS2D
