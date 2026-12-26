import Mathlib
import LeanBoard.NS2D.Modes
import LeanBoard.NS2D.SobolevTorus

/-! L13b: sums, multipliers and products of smooth modes are smooth modes. Plan: `plan/ns-2d.md`. -/

open MeasureTheory Set Filter Topology Complex
open scoped BigOperators ContDiff Laplacian

namespace LeanBoard.NS2D

theorem smoothModes_of_sobolev {v : ℝ → Mode2} (h : ∀ k i, ContDiffOn ℝ ∞ (fun τ => v τ k i) (Ici 0))
    (hb : ∀ j m : ℕ, ∀ T ≥ 0, ∃ M : ℝ, ∀ t ∈ Icc 0 T,
      MemH (m : ℝ) (fun k i => iteratedDerivWithin j (fun τ => v τ k i) (Ici 0) t) ∧
      sobolevNormSq (m : ℝ) (fun k i => iteratedDerivWithin j (fun τ => v τ k i) (Ici 0) t) ≤ M) (i : Fin 2) :
    SmoothModes fun t k => v t k i := by
  sorry

theorem SmoothModes.add {a b : ℝ → ScalarMode} (ha : SmoothModes a) (hb : SmoothModes b) :
    SmoothModes fun t k => a t k + b t k := by
  sorry

/-- A multiplier of polynomial growth: derivatives, the Laplacian, the Leray projection, the pressure. -/
theorem SmoothModes.multiplier {a : ℝ → ScalarMode} (ha : SmoothModes a) {c : Freq → ℂ} {C : ℝ} {n : ℕ}
    (hc : ∀ k, ‖c k‖ ≤ C * sobolevWeight k ^ n) : SmoothModes fun t k => c k * a t k := by
  sorry

theorem SmoothModes.conv {a b : ℝ → ScalarMode} (ha : SmoothModes a) (hb : SmoothModes b) :
    SmoothModes fun t => scalarConv (a t) (b t) := by
  sorry

theorem evalScalar_conv {a b : ScalarMode} (ha : RapidScalar a) (hb : RapidScalar b) (x : ClayNavierStokes.Space 2) :
    evalScalar (scalarConv a b) x = evalScalar a x * evalScalar b x := by
  sorry

end LeanBoard.NS2D
