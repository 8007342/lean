import Mathlib
import LeanBoard.Defs.ClayNavierStokes

/-!
# Shared definitions for 2D periodic Navier–Stokes regularity

Written by the Antigravity forge as part of `plan/ns-2d.md`. Every file in `LeanBoard/NS2D/` uses these definitions, so that the
pieces fit together. They are working definitions: the final theorem is stated with `ClayNavierStokes` only.
Change one only after telling everybody who works on `plan/ns-2d.md`.
-/

open MeasureTheory Set Filter Topology Complex
open scoped BigOperators ContDiff Laplacian

namespace LeanBoard.NS2D

/-- A 2D lattice frequency `k ∈ ℤ²`. -/
abbrev Freq := Fin 2 → ℤ

/-- Squared Euclidean norm `|k|² = k₀² + k₁²` as a real number. -/
def freqNormSq (k : Freq) : ℝ :=
  (k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2

/-- Sobolev weight `(1 + |k|²)` for a 2D frequency `k`. -/
def sobolevWeight (k : Freq) : ℝ :=
  1 + freqNormSq k

/-- Symmetric finite Fourier box `B_N = {k ∈ ℤ² | |k₀| ≤ N ∧ |k₁| ≤ N}`.
Symmetry (`-k ∈ B_N ↔ k ∈ B_N`) ensures Galerkin truncations preserve real-valued fields. -/
def freqBox (N : ℕ) : Finset Freq :=
  Fintype.piFinset fun _ : Fin 2 => Finset.Icc (-(N : ℤ)) (N : ℤ)

/-- Complex Fourier coefficient sequence of a 2D vector field on `𝕋²`. -/
abbrev Mode2 := Freq → Fin 2 → ℂ

/-- Complex Fourier coefficient sequence of a scalar field on `𝕋²`. -/
abbrev ScalarMode := Freq → ℂ

/-- Reality condition: `u(-k) = conj (u k)` (corresponds to real-valued fields on `𝕋²`). -/
def IsRealMode (u : Mode2) : Prop :=
  ∀ k i, u (-k) i = star (u k i)

/-- Divergence-free condition on Fourier modes: `k₀ u₀(k) + k₁ u₁(k) = 0`. -/
def IsDivFreeMode (u : Mode2) : Prop :=
  ∀ k, (k 0 : ℂ) * u k 0 + (k 1 : ℂ) * u k 1 = 0

/-- Support inside the symmetric box `B_N`. -/
def SupportedIn (N : ℕ) (u : Mode2) : Prop :=
  ∀ k, k ∉ freqBox N → u k = 0

/-- Squared norm `|w|² = |w₀|² + |w₁|²` of a vector in `ℂ²`. -/
noncomputable def vecNormSq (w : Fin 2 → ℂ) : ℝ :=
  ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2

/-- Hermitian inner product `⟨w, z⟩ = w₀ conj(z₀) + w₁ conj(z₁)` on `ℂ²`. -/
def vecInner (w z : Fin 2 → ℂ) : ℂ :=
  w 0 * star (z 0) + w 1 * star (z 1)

/-- Discrete `H^s` squared seminorm `∑_k (1 + |k|²)^s |u(k)|²` (infinite sums use `tsum`). -/
noncomputable def sobolevNormSq (s : ℝ) (u : Mode2) : ℝ :=
  ∑' k : Freq, sobolevWeight k ^ s * vecNormSq (u k)

/-- Membership in the periodic Sobolev space `H^s(𝕋², ℂ²)`. -/
def MemH (s : ℝ) (u : Mode2) : Prop :=
  Summable fun k : Freq => sobolevWeight k ^ s * vecNormSq (u k)

/-- Rapidly decaying Fourier modes (`C^∞` on `𝕋²`). -/
def RapidDecay (u : Mode2) : Prop :=
  ∀ m : ℕ, MemH (m : ℝ) u

/-- Discrete Fourier truncation `P_N` onto `freqBox N`. -/
noncomputable def truncBox (N : ℕ) (u : Mode2) : Mode2 :=
  fun k => if k ∈ freqBox N then u k else 0

/-- Fourier multiplier of the Laplacian: `Δ u ↔ -(2π)² |k|² u(k)`. -/
noncomputable def laplacianMode (u : Mode2) : Mode2 :=
  fun k i => (-(2 * Real.pi) ^ 2 * freqNormSq k : ℂ) * u k i

/-- 2D scalar vorticity on Fourier modes: `ω = ∂₁ u₂ - ∂₂ u₁ ↔ 2πi (k₀ u₁(k) - k₁ u₀(k))`. -/
noncomputable def vorticityMode (u : Mode2) : ScalarMode :=
  fun k => (2 * Real.pi * Complex.I) * ((k 0 : ℂ) * u k 1 - (k 1 : ℂ) * u k 0)

/-- Heat multiplier on 2D torus modes: `exp (-t ν (2π)² |k|²)`. -/
noncomputable def heatFactor (nu t : ℝ) (k : Freq) : ℝ :=
  Real.exp (-nu * max t 0 * (2 * Real.pi) ^ 2 * freqNormSq k)

/-- Heat flow on 2D torus Fourier modes. -/
noncomputable def heatFlow (nu t : ℝ) (u : Mode2) : Mode2 :=
  fun k i => (heatFactor nu t k : ℂ) * u k i

/-- Leray projection on a single Fourier mode `k ∈ ℤ²`:
for `k ≠ 0`, `P_k(w) = w - ((k · w) / |k|²) k`; for `k = 0`, `P_0(w) = w`. -/
noncomputable def lerayAt (k : Freq) (w : Fin 2 → ℂ) : Fin 2 → ℂ :=
  if k = 0 then w
  else
    let dot : ℂ := (k 0 : ℂ) * w 0 + (k 1 : ℂ) * w 1
    fun i => w i - (dot / (freqNormSq k : ℂ)) * (k i : ℂ)

/-- Leray projection on 2D torus Fourier modes. -/
noncomputable def lerayMode (u : Mode2) : Mode2 :=
  fun k => lerayAt k (u k)

/-- Discrete convolution `(u * w)(k) = ∑_{m + n = k} u(m) w(n)` of scalar modes (finite support or summable). -/
noncomputable def scalarConv (a b : ScalarMode) : ScalarMode :=
  fun k => ∑' m : Freq, a m * b (k - m)

/-- Fourier-side advection nonlinearity `B(u, w) = (u · ∇) w`:
`B(u, w)(k)_j = 2πi ∑_m (u₀(m)(k₀ - m₀) + u₁(m)(k₁ - m₁)) w_j(k - m)`. -/
noncomputable def advectMode (u w : Mode2) : Mode2 :=
  fun k j =>
    (2 * Real.pi * Complex.I) *
      ∑' m : Freq, ((u m 0 * ((k 0 - m 0 : ℤ) : ℂ) + u m 1 * ((k 1 - m 1 : ℤ) : ℂ)) * w (k - m) j)

/-- Projected Galerkin nonlinearity `B_N(u, w) = P_N (Leray (advectMode u w))`. -/
noncomputable def galerkinNonlin (N : ℕ) (u w : Mode2) : Mode2 :=
  truncBox N (lerayMode (advectMode u w))

/-- A Galerkin solution `u : ℝ → Mode2` at truncation `N` with viscosity `ν` and initial modes `u₀`. -/
def IsGalerkinSol (N : ℕ) (nu : ℝ) (u₀ : Mode2) (u : ℝ → Mode2) : Prop :=
  (∀ t ≥ 0, SupportedIn N (u t) ∧ IsRealMode (u t) ∧ IsDivFreeMode (u t)) ∧
  u 0 = truncBox N u₀ ∧
  ∀ t ≥ 0, ∀ k ∈ freqBox N, ∀ i : Fin 2,
    HasDerivWithinAt (fun τ => u τ k i)
      ((nu : ℂ) * laplacianMode (u t) k i - galerkinNonlin N (u t) (u t) k i)
      (Ici 0) t

/-- Fourier series evaluation `∑_k u(k) e^{2πi k · x}` as a real vector in `Space 2` (taking `.re`). -/
noncomputable def evalMode (u : Mode2) (x : ClayNavierStokes.Space 2) : ClayNavierStokes.Space 2 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm fun i =>
    (∑' k : Freq, u k i * Complex.exp (2 * Real.pi * Complex.I * ((k 0 : ℂ) * (x 0 : ℂ) + (k 1 : ℂ) * (x 1 : ℂ)))).re

/-! ## Signs used everywhere -/

lemma freqNormSq_nonneg (k : Freq) : 0 ≤ freqNormSq k := by unfold freqNormSq; positivity

lemma one_le_sobolevWeight (k : Freq) : 1 ≤ sobolevWeight k := by
  unfold sobolevWeight; linarith [freqNormSq_nonneg k]

lemma sobolevWeight_pos (k : Freq) : 0 < sobolevWeight k := by
  linarith [one_le_sobolevWeight k]

lemma vecNormSq_nonneg (w : Fin 2 → ℂ) : 0 ≤ vecNormSq w := by unfold vecNormSq; positivity

end LeanBoard.NS2D
