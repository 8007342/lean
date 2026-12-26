import Mathlib
import LeanBoard.NS2D.Modes

/-! L13a: a Fourier series with smooth modes is a smooth function, and may be differentiated term by term. Plan: `plan/ns-2d.md`. -/

open MeasureTheory Set Filter Topology Complex
open scoped BigOperators ContDiff Laplacian

namespace LeanBoard.NS2D

theorem SmoothModes.rapid {a : ℝ → ScalarMode} (ha : SmoothModes a) {t : ℝ} (ht : 0 ≤ t) : RapidScalar (a t) := by
  sorry

theorem RapidScalar.summable {a : ScalarMode} (ha : RapidScalar a) (x : ClayNavierStokes.Space 2) :
    Summable fun k => a k * wave k x := by
  sorry

theorem RapidScalar.diff {a : ScalarMode} (ha : RapidScalar a) (j : Fin 2) : RapidScalar (diffMode j a) := by
  sorry

theorem evalScalar_periodic (a : ScalarMode) : ClayNavierStokes.IsOnePeriodic (evalScalar a) := by
  sorry

theorem evalScalar_contDiff {a : ScalarMode} (ha : RapidScalar a) : ContDiff ℝ ∞ (evalScalar a) := by
  sorry

theorem evalScalar_fderiv {a : ScalarMode} (ha : RapidScalar a) (x e : ClayNavierStokes.Space 2) :
    fderiv ℝ (evalScalar a) x e = ∑ j : Fin 2, (e j : ℂ) * evalScalar (diffMode j a) x := by
  sorry

theorem evalScalar_hasDerivWithinAt {a : ℝ → ScalarMode} (ha : SmoothModes a) {t : ℝ} (ht : 0 ≤ t)
    (x : ClayNavierStokes.Space 2) :
    HasDerivWithinAt (fun τ => evalScalar (a τ) x) (evalScalar (dtMode a t) x) (Ici 0) t := by
  sorry

/-- Smooth in space and time together, up to and including time 0. -/
theorem evalScalar_contDiffOn {a : ℝ → ScalarMode} (ha : SmoothModes a) :
    ContDiffOn ℝ ∞ (fun p : ClayNavierStokes.Space 2 × ℝ => evalScalar (a p.2) p.1) (univ ×ˢ Ici 0) := by
  sorry

end LeanBoard.NS2D
