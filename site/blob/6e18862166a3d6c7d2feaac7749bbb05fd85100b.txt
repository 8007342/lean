import Mathlib
import LeanBoard.Defs.ClayNavierStokes

/-!
# Shared definitions for 3D periodic Navier–Stokes (`plan/ns-next.md`)

Every file in `LeanBoard/NS3D/` imports these definitions and elementary helpers so the pieces fit
together cleanly without duplicating definitions or basic bounds. The final theorems are stated
purely in `ClayNavierStokes` vocabulary (`LocalNavierStokesPeriodic`, `HalfOpenNavierStokesPeriodic`).
-/

open MeasureTheory Set Filter Topology Complex
open scoped BigOperators ContDiff Laplacian

namespace LeanBoard.NS3D

/-! ## Statement-level structures on `Space 3` (pure `ClayNavierStokes` vocabulary) -/

/-- A smooth, 1-periodic solution `(v, p)` to the unforced 3D Navier–Stokes equations on the closed
time interval `[0, T]` (`T > 0`), mirroring `ClayNavierStokes.NavierStokesExistenceAndSmoothnessPeriodic`. -/
structure LocalNavierStokesPeriodic
    (nu T : ℝ) (u₀ : ClayNavierStokes.Space 3 → ClayNavierStokes.Space 3)
    (v : ClayNavierStokes.Space 3 → ℝ → ClayNavierStokes.Space 3)
    (p : ClayNavierStokes.Space 3 → ℝ → ℝ) : Prop where
  navier_stokes : ∀ x, ∀ t ∈ Icc (0 : ℝ) T,
    derivWithin (v x ·) (Icc 0 T) t + fderiv ℝ (v · t) x (v x t) =
      nu • Δ (v · t) x - gradient (p · t) x
  div_free : ∀ x, ∀ t ∈ Icc (0 : ℝ) T, ClayNavierStokes.divergence (v · t) x = 0
  initial_condition : ∀ x, v x 0 = u₀ x
  velocity_smooth : ContDiffOn ℝ ∞ (↿v) (Set.univ ×ˢ Icc 0 T)
  pressure_smooth : ContDiffOn ℝ ∞ (↿p) (Set.univ ×ˢ Icc 0 T)
  isOnePeriodic_velocity : ∀ t ∈ Icc (0 : ℝ) T, ClayNavierStokes.IsOnePeriodic (v · t)
  isOnePeriodic_pressure : ∀ t ∈ Icc (0 : ℝ) T, ClayNavierStokes.IsOnePeriodic (p · t)

/-- A smooth, 1-periodic solution `(v, p)` to the unforced 3D Navier–Stokes equations on the half-open
time interval `[0, T)` (`T > 0`), used for the Phase 2 continuation criterion. -/
structure HalfOpenNavierStokesPeriodic
    (nu T : ℝ) (u₀ : ClayNavierStokes.Space 3 → ClayNavierStokes.Space 3)
    (v : ClayNavierStokes.Space 3 → ℝ → ClayNavierStokes.Space 3)
    (p : ClayNavierStokes.Space 3 → ℝ → ℝ) : Prop where
  navier_stokes : ∀ x, ∀ t ∈ Ico (0 : ℝ) T,
    derivWithin (v x ·) (Ico 0 T) t + fderiv ℝ (v · t) x (v x t) =
      nu • Δ (v · t) x - gradient (p · t) x
  div_free : ∀ x, ∀ t ∈ Ico (0 : ℝ) T, ClayNavierStokes.divergence (v · t) x = 0
  initial_condition : ∀ x, v x 0 = u₀ x
  velocity_smooth : ContDiffOn ℝ ∞ (↿v) (Set.univ ×ˢ Ico 0 T)
  pressure_smooth : ContDiffOn ℝ ∞ (↿p) (Set.univ ×ˢ Ico 0 T)
  isOnePeriodic_velocity : ∀ t ∈ Ico (0 : ℝ) T, ClayNavierStokes.IsOnePeriodic (v · t)
  isOnePeriodic_pressure : ∀ t ∈ Ico (0 : ℝ) T, ClayNavierStokes.IsOnePeriodic (p · t)

/-! ## Shared 3D Fourier-mode working definitions on `𝕋³ = (ℝ/ℤ)³` -/

/-- A 3D lattice frequency `k ∈ ℤ³`. -/
abbrev Freq3 := Fin 3 → ℤ

/-- Squared Euclidean norm `|k|² = k₀² + k₁² + k₂²` as a real number. -/
def freqNormSq3 (k : Freq3) : ℝ :=
  (k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2 + (k 2 : ℝ) ^ 2

/-- Sobolev weight `1 + |k|²` for a 3D frequency `k`. -/
def sobolevWeight3 (k : Freq3) : ℝ :=
  1 + freqNormSq3 k

/-- Symmetric finite Fourier box `B_N = [-N, N]³ ⊂ ℤ³`. -/
def freqBox3 (N : ℕ) : Finset Freq3 :=
  Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(N : ℤ)) (N : ℤ)

/-- Complex Fourier coefficient sequence of a 3D vector field on `𝕋³`. -/
abbrev Mode3 := Freq3 → Fin 3 → ℂ

/-- Complex Fourier coefficient sequence of a scalar field on `𝕋³`. -/
abbrev ScalarMode3 := Freq3 → ℂ

/-- Reality condition: `u(-k) = conj (u k)`. -/
def IsRealMode3 (u : Mode3) : Prop :=
  ∀ k i, u (-k) i = star (u k i)

/-- Divergence-free condition on 3D Fourier modes: `k · u(k) = 0`. -/
def IsDivFreeMode3 (u : Mode3) : Prop :=
  ∀ k, (k 0 : ℂ) * u k 0 + (k 1 : ℂ) * u k 1 + (k 2 : ℂ) * u k 2 = 0

/-- Support inside the symmetric box `B_N`. -/
def SupportedIn3 (N : ℕ) (u : Mode3) : Prop :=
  ∀ k, k ∉ freqBox3 N → u k = 0

/-- Squared norm `|w|² = |w₀|² + |w₁|² + |w₂|²` of a vector in `ℂ³`. -/
noncomputable def vecNormSq3 (w : Fin 3 → ℂ) : ℝ :=
  ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 + ‖w 2‖ ^ 2

/-- Hermitian inner product `⟨w, z⟩ = w₀ conj(z₀) + w₁ conj(z₁) + w₂ conj(z₂)` on `ℂ³`. -/
def vecInner3 (w z : Fin 3 → ℂ) : ℂ :=
  w 0 * star (z 0) + w 1 * star (z 1) + w 2 * star (z 2)

/-- Discrete `H^s` squared seminorm `∑_k (1 + |k|²)^s |u(k)|²`. -/
noncomputable def sobolevNormSq3 (s : ℝ) (u : Mode3) : ℝ :=
  ∑' k : Freq3, sobolevWeight3 k ^ s * vecNormSq3 (u k)

/-- Membership in the periodic Sobolev space `H^s(𝕋³, ℂ³)`. -/
def MemH3 (s : ℝ) (u : Mode3) : Prop :=
  Summable fun k : Freq3 => sobolevWeight3 k ^ s * vecNormSq3 (u k)

/-- Rapidly decaying 3D Fourier modes (`C^∞` on `𝕋³`). -/
def RapidDecay3 (u : Mode3) : Prop :=
  ∀ m : ℕ, MemH3 (m : ℝ) u

/-- Discrete Fourier truncation `P_N` onto `freqBox3 N`. -/
noncomputable def truncBox3 (N : ℕ) (u : Mode3) : Mode3 :=
  fun k => if k ∈ freqBox3 N then u k else 0

/-- Fourier multiplier of the Laplacian: `Δ u ↔ -(2π)² |k|² u(k)`. -/
noncomputable def laplacianMode3 (u : Mode3) : Mode3 :=
  fun k i => (-(2 * Real.pi) ^ 2 * freqNormSq3 k : ℂ) * u k i

/-- Leray projection on a single 3D Fourier mode `k ∈ ℤ³`. -/
noncomputable def lerayAt3 (k : Freq3) (w : Fin 3 → ℂ) : Fin 3 → ℂ :=
  if k = 0 then w
  else
    let dot : ℂ := (k 0 : ℂ) * w 0 + (k 1 : ℂ) * w 1 + (k 2 : ℂ) * w 2
    fun i => w i - (dot / (freqNormSq3 k : ℂ)) * (k i : ℂ)

/-- Leray projection on 3D torus Fourier modes. -/
noncomputable def lerayMode3 (u : Mode3) : Mode3 :=
  fun k => lerayAt3 k (u k)

/-- Discrete convolution of 3D scalar modes. -/
noncomputable def scalarConv3 (a b : ScalarMode3) : ScalarMode3 :=
  fun k => ∑' m : Freq3, a m * b (k - m)

/-- Fourier-side 3D advection nonlinearity `B(u, w) = (u · ∇) w`. -/
noncomputable def advectMode3 (u w : Mode3) : Mode3 :=
  fun k j =>
    (2 * Real.pi * Complex.I) *
      ∑' m : Freq3,
        ((u m 0 * ((k 0 - m 0 : ℤ) : ℂ) +
          u m 1 * ((k 1 - m 1 : ℤ) : ℂ) +
          u m 2 * ((k 2 - m 2 : ℤ) : ℂ)) * w (k - m) j)

/-- Projected 3D Galerkin nonlinearity `B_N(u, w) = P_N (Leray (advectMode3 u w))`. -/
noncomputable def galerkinNonlin3 (N : ℕ) (u w : Mode3) : Mode3 :=
  truncBox3 N (lerayMode3 (advectMode3 u w))

/-- A 3D Galerkin solution `u : ℝ → Mode3` at truncation `N` with viscosity `ν` and initial modes `u₀`. -/
def IsGalerkinSol3 (N : ℕ) (nu : ℝ) (u₀ : Mode3) (u : ℝ → Mode3) : Prop :=
  (∀ t ≥ 0, SupportedIn3 N (u t) ∧ IsRealMode3 (u t) ∧ IsDivFreeMode3 (u t)) ∧
  u 0 = truncBox3 N u₀ ∧
  ∀ t ≥ 0, ∀ k ∈ freqBox3 N, ∀ i : Fin 3,
    HasDerivWithinAt (fun τ => u τ k i)
      ((nu : ℂ) * laplacianMode3 (u t) k i - galerkinNonlin3 N (u t) (u t) k i)
      (Ici 0) t

/-- 3D Fourier series evaluation `∑_k u(k) e^{2πi k · x}` as a real vector in `Space 3`. -/
noncomputable def evalMode3 (u : Mode3) (x : ClayNavierStokes.Space 3) : ClayNavierStokes.Space 3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm fun i =>
    (∑' k : Freq3, u k i *
      Complex.exp (2 * Real.pi * Complex.I *
        ((k 0 : ℂ) * (x 0 : ℂ) + (k 1 : ℂ) * (x 1 : ℂ) + (k 2 : ℂ) * (x 2 : ℂ)))).re

/-! ## Elementary shared helper lemmas (defined once for all `NS3D` modules) -/

lemma freqNormSq3_nonneg (k : Freq3) : 0 ≤ freqNormSq3 k := by
  unfold freqNormSq3; positivity

lemma freqNormSq3_neg (k : Freq3) : freqNormSq3 (-k) = freqNormSq3 k := by
  simp [freqNormSq3]

lemma one_le_sobolevWeight3 (k : Freq3) : 1 ≤ sobolevWeight3 k := by
  unfold sobolevWeight3; linarith [freqNormSq3_nonneg k]

lemma sobolevWeight3_pos (k : Freq3) : 0 < sobolevWeight3 k := by
  linarith [one_le_sobolevWeight3 k]

lemma vecNormSq3_nonneg (w : Fin 3 → ℂ) : 0 ≤ vecNormSq3 w := by
  unfold vecNormSq3; positivity

lemma neg_mem_freqBox3 {N : ℕ} {k : Freq3} : -k ∈ freqBox3 N ↔ k ∈ freqBox3 N := by
  simp only [freqBox3, Fintype.mem_piFinset, Finset.mem_Icc, Pi.neg_apply]
  constructor <;> intro h i <;> have := h i <;> constructor <;> omega

lemma freqNormSq3_cast (k : Freq3) :
    (freqNormSq3 k : ℂ) = (k 0 : ℂ) ^ 2 + (k 1 : ℂ) ^ 2 + (k 2 : ℂ) ^ 2 := by
  simp [freqNormSq3]

lemma freqNormSq3_ne_zero {k : Freq3} (hk : k ≠ 0) : freqNormSq3 k ≠ 0 := by
  intro h
  unfold freqNormSq3 at h
  apply hk
  have h0 : (k 0 : ℝ) = 0 := by nlinarith [sq_nonneg (k 0 : ℝ), sq_nonneg (k 1 : ℝ), sq_nonneg (k 2 : ℝ)]
  have h1 : (k 1 : ℝ) = 0 := by nlinarith [sq_nonneg (k 0 : ℝ), sq_nonneg (k 1 : ℝ), sq_nonneg (k 2 : ℝ)]
  have h2 : (k 2 : ℝ) = 0 := by nlinarith [sq_nonneg (k 0 : ℝ), sq_nonneg (k 1 : ℝ), sq_nonneg (k 2 : ℝ)]
  ext i
  fin_cases i
  · exact_mod_cast h0
  · exact_mod_cast h1
  · exact_mod_cast h2

lemma sobolev_term3_nonneg (s : ℝ) (u : Mode3) (k : Freq3) :
    0 ≤ sobolevWeight3 k ^ s * vecNormSq3 (u k) :=
  mul_nonneg (Real.rpow_nonneg (sobolevWeight3_pos k).le _) (vecNormSq3_nonneg _)

lemma sobolevNormSq3_nonneg (s : ℝ) (u : Mode3) : 0 ≤ sobolevNormSq3 s u :=
  tsum_nonneg (sobolev_term3_nonneg s u)

lemma memH3_of_supportedIn3 {N : ℕ} {u : Mode3} (hu : SupportedIn3 N u) (s : ℝ) : MemH3 s u := by
  refine summable_of_ne_finset_zero (s := freqBox3 N) fun k hk => ?_
  have h0 : u k = 0 := hu k hk
  simp [h0, vecNormSq3]

lemma sobolevNormSq3_eq_sum {N : ℕ} {u : Mode3} (hu : SupportedIn3 N u) (s : ℝ) :
    sobolevNormSq3 s u = ∑ k ∈ freqBox3 N, sobolevWeight3 k ^ s * vecNormSq3 (u k) := by
  unfold sobolevNormSq3
  exact tsum_eq_sum fun k hk => by
    have h0 : u k = 0 := hu k hk
    simp [h0, vecNormSq3]

end LeanBoard.NS3D
