import Mathlib
import LeanBoard.NS2D.GalerkinODE
import LeanBoard.NS2D.TimeDeriv

/-! L12: a limit of the Galerkin solutions. Statements: `LeanBoard/Drafts/NS2D.lean`; plan: `plan/ns-2d.md`. -/

open MeasureTheory Set Filter Topology Complex
open scoped BigOperators ContDiff Laplacian

namespace LeanBoard.NS2D

/-- **L12:** Arzelà–Ascoli + Cantor diagonal extraction across countable `k ∈ ℤ²`:
from a sequence of Galerkin solutions `u_N`, extract a limit trajectory `v̂ : ℝ → Mode2` that is
smooth in time, rapidly decaying in `k` uniformly on compact `[0, T]`, and satisfies the
infinite-mode projected Navier–Stokes ODE for every `k ∈ ℤ²` and `t ≥ 0`. -/
theorem diagonal_limit_modes {nu : ℝ} (hnu : 0 < nu) {u₀ : Mode2}
    (hu₀ : RapidDecay u₀) (hu₀R : IsRealMode u₀) (hu₀D : IsDivFreeMode u₀) :
    ∃ v : ℝ → Mode2,
      (∀ t ≥ 0, RapidDecay (v t) ∧ IsRealMode (v t) ∧ IsDivFreeMode (v t)) ∧
      v 0 = u₀ ∧
      (∀ k i, ContDiffOn ℝ ∞ (fun τ => v τ k i) (Ici 0)) ∧
      (∀ j m : ℕ, ∀ T ≥ 0, ∃ M : ℝ, ∀ t ∈ Icc 0 T,
        MemH (m : ℝ) (fun k i => iteratedDerivWithin j (fun τ => v τ k i) (Ici 0) t) ∧
        sobolevNormSq (m : ℝ) (fun k i => iteratedDerivWithin j (fun τ => v τ k i) (Ici 0) t) ≤ M) ∧
      ∀ t ≥ 0, ∀ k : Freq, ∀ i : Fin 2,
        HasDerivWithinAt (fun τ => v τ k i)
          ((nu : ℂ) * laplacianMode (v t) k i - lerayMode (advectMode (v t) (v t)) k i)
          (Ici 0) t := by
  sorry

end LeanBoard.NS2D
