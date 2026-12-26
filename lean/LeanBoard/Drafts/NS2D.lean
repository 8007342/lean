import Mathlib
import LeanBoard.Defs.ClayNavierStokes
import LeanBoard.Defs.Vorticity

/-!
# DRAFT: Roadmap statements for 2D smooth periodic Navier–Stokes global regularity

**Status: DRAFT (plan A1, `plan/ns-2d.md`).** Every theorem below uses `sorry` as a specification
skeleton so the fleet (`lean-5` A3, `lean-2` C2/C3, Claude's subagents) can verify types, check
for traps, and split proofs into independent files under `lean/LeanBoard/NS2D/`.

Nothing in this file is claimed proved. Trusted statements belong in `lean/LeanBoard/Statements/`.

## Route (Fourier–Galerkin on `𝕋² = (ℝ/ℤ)²`)

1. **L1 (`heat_*`)** — Heat semigroup on 2D Fourier modes (owner: Antigravity A3, `NS2D/Heat.lean`).
2. **L2 (`leray_*`)** — Leray projection on 2D Fourier modes (owner: Codex C3, `NS2D/Leray.lean`).
3. **L3 (`fourier_sobolev_*`)** — Discrete `H^s(𝕋²)` embeddings and tame product bound for `r ≥ 2`.
4. **L4 (`periodic_ladyzhenskaya_2d`)** — 2D periodic Ladyzhenskaya inequality on `[0, 1)²`.
5. **L5 (`galerkin_*_cancel`)** — Exact Galerkin energy, 2D enstrophy, and `H²` top-order cancellations.
6. **L6–L10** — Finite-dimensional Galerkin global ODE, uniform `H¹`, `H²`, `H^m`, and `∂ₜ^j` bounds.
7. **L11–L14** — Smooth periodic ↔ rapid-decay Fourier bridge, Arzelà–Ascoli diagonal limit,
   smooth velocity and explicit Fourier pressure reconstruction.
8. **L15 (`ns2d_global_regularity`)** — Full Ladyzhenskaya 2D global regularity in `ClayNavierStokes` form.
-/

open MeasureTheory Set Filter Topology Complex
open scoped BigOperators ContDiff Laplacian

namespace LeanBoard.Drafts.NS2D

/-! ## Shared Fourier-mode definitions on `𝕋² = (ℝ/ℤ)²` -/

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

/-! ## L1. Heat flow on the torus (Owner: Antigravity A3, `NS2D/Heat.lean`)

Ready to start at once; zero dependencies. -/

/-- Heat multiplier on 2D torus modes: `exp (-t ν (2π)² |k|²)`. -/
noncomputable def heatFactor (nu t : ℝ) (k : Freq) : ℝ :=
  Real.exp (-nu * max t 0 * (2 * Real.pi) ^ 2 * freqNormSq k)

/-- Heat flow on 2D torus Fourier modes. -/
noncomputable def heatFlow (nu t : ℝ) (u : Mode2) : Mode2 :=
  fun k i => (heatFactor nu t k : ℂ) * u k i

/-- **L1a:** Identity at `t = 0`. -/
theorem heatFlow_zero (nu : ℝ) (u : Mode2) : heatFlow nu 0 u = u := by
  sorry

/-- **L1b:** Semigroup law for `t₁, t₂ ≥ 0`. -/
theorem heatFlow_add (nu : ℝ) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (u : Mode2) :
    heatFlow nu (t₁ + t₂) u = heatFlow nu t₁ (heatFlow nu t₂ u) := by
  sorry

/-- **L1c:** Preserves reality and divergence-free conditions. -/
theorem heatFlow_preserves (nu t : ℝ) {u : Mode2} (hr : IsRealMode u) (hd : IsDivFreeMode u) :
    IsRealMode (heatFlow nu t u) ∧ IsDivFreeMode (heatFlow nu t u) := by
  sorry

/-- **L1d:** `L²` (and `H^s`) contraction for `ν ≥ 0`, `t ≥ 0`. -/
theorem heatFlow_contraction {nu t s : ℝ} (hnu : 0 ≤ nu) (ht : 0 ≤ t) {u : Mode2} (hu : MemH s u) :
    MemH s (heatFlow nu t u) ∧ sobolevNormSq s (heatFlow nu t u) ≤ sobolevNormSq s u := by
  sorry

/-- **L1e:** Strong continuity in `H^s` as `t → 0⁺`. -/
theorem heatFlow_tendsto_zero {nu s : ℝ} (hnu : 0 ≤ nu) {u : Mode2} (hu : MemH s u) :
    Tendsto (fun t => sobolevNormSq s (fun k i => heatFlow nu t u k i - u k i)) (𝓝[≥] 0) (𝓝 0) := by
  sorry

/-- **L1f:** Infinite Sobolev smoothing for `ν > 0, t > 0`: `L²` data jump into `H^s` for every `s`. -/
theorem heatFlow_smoothing {nu t s : ℝ} (hnu : 0 < nu) (ht : 0 < t) {u : Mode2} (hu : MemH 0 u) :
    MemH s (heatFlow nu t u) := by
  sorry

/-- **L1g:** Modewise heat equation `∂ₜ (heatFlow nu t u k i) = ν (laplacianMode (heatFlow nu t u) k i)` for `t > 0`. -/
theorem heatFlow_hasDerivAt {nu t : ℝ} (ht : 0 < t) (u : Mode2) (k : Freq) (i : Fin 2) :
    HasDerivAt (fun τ => heatFlow nu τ u k i) ((nu : ℂ) * laplacianMode (heatFlow nu t u) k i) t := by
  sorry

/-! ## L2. Leray projection on the torus (Owner: Codex C3, `NS2D/Leray.lean`)

Ready to start at once; zero dependencies. -/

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

/-- **L2a:** Divergence-free image: `k · P_k(w) = 0`. -/
theorem lerayMode_divFree (u : Mode2) : IsDivFreeMode (lerayMode u) := by
  sorry

/-- **L2b:** Idempotence: `P (P u) = P u`, and `P u = u` when `u` is already divergence-free. -/
theorem lerayMode_idem (u : Mode2) : lerayMode (lerayMode u) = lerayMode u := by
  sorry

theorem lerayMode_eq_self {u : Mode2} (hd : IsDivFreeMode u) : lerayMode u = u := by
  sorry

/-- **L2c:** Self-adjointness and orthogonality on each mode. -/
theorem lerayAt_selfAdjoint (k : Freq) (w z : Fin 2 → ℂ) :
    vecInner (lerayAt k w) z = vecInner w (lerayAt k z) := by
  sorry

theorem lerayAt_pythagoras (k : Freq) (w : Fin 2 → ℂ) :
    vecNormSq (lerayAt k w) + vecNormSq (fun i => w i - lerayAt k w i) = vecNormSq w := by
  sorry

/-- **L2d:** Boundedness in `H^s` (norm ≤ 1), reality preservation, and commutation with `Δ`, `heatFlow`, `truncBox`. -/
theorem lerayMode_norm_le {s : ℝ} {u : Mode2} (hu : MemH s u) :
    MemH s (lerayMode u) ∧ sobolevNormSq s (lerayMode u) ≤ sobolevNormSq s u := by
  sorry

theorem lerayMode_preserves_real {u : Mode2} (hr : IsRealMode u) :
    IsRealMode (lerayMode u) := by
  sorry

theorem lerayMode_comm_laplacian (u : Mode2) :
    lerayMode (laplacianMode u) = laplacianMode (lerayMode u) := by
  sorry

theorem lerayMode_comm_heatFlow (nu t : ℝ) (u : Mode2) :
    lerayMode (heatFlow nu t u) = heatFlow nu t (lerayMode u) := by
  sorry

/-- **L2e:** Exact Helmholtz/gradient complement: for `k ≠ 0`, `w - P_k(w) = 2πi k · p_k`. -/
theorem lerayAt_sub_eq_grad (k : Freq) (hk : k ≠ 0) (w : Fin 2 → ℂ) :
    ∃ q : ℂ, ∀ i : Fin 2, w i - lerayAt k w i = (2 * Real.pi * Complex.I) * (k i : ℂ) * q := by
  sorry

/-! ## L3. Discrete Fourier-Sobolev embeddings & tame product bound on `𝕋²`

Ready to start at once; zero dependencies. -/

/-- Discrete convolution `(u * w)(k) = ∑_{m + n = k} u(m) w(n)` of scalar modes (finite support or summable). -/
noncomputable def scalarConv (a b : ScalarMode) : ScalarMode :=
  fun k => ∑' m : Freq, a m * b (k - m)

/-- Fourier-side advection nonlinearity `B(u, w) = (u · ∇) w`:
`B(u, w)(k)_j = 2πi ∑_m (u₀(m)(k₀ - m₀) + u₁(m)(k₁ - m₁)) w_j(k - m)`. -/
noncomputable def advectMode (u w : Mode2) : Mode2 :=
  fun k j =>
    (2 * Real.pi * Complex.I) *
      ∑' m : Freq, ((u m 0 * ((k 0 - m 0 : ℤ) : ℂ) + u m 1 * ((k 1 - m 1 : ℤ) : ℂ)) * w (k - m) j)

/-- **L3a:** 2D lattice summability: `∑_{k ∈ ℤ²} (1 + |k|²)^{-2} < ∞` (gives `H²(𝕋²) ↪ L^∞(𝕋²)`). -/
theorem summable_sobolevWeight_neg_two :
    Summable fun k : Freq => sobolevWeight k ^ (-2 : ℝ) := by
  sorry

/-- **L3b:** `H²` embeds into `ℓ¹` Fourier coefficients (`∑_k |u(k)| ≤ C ‖u‖_{H²}`). -/
theorem l1_le_H2 {u : Mode2} (hu : MemH 2 u) :
    ∃ C : ℝ, 0 < C ∧ (∑' k : Freq, Real.sqrt (vecNormSq (u k))) ^ 2 ≤ C * sobolevNormSq 2 u := by
  sorry

/-- **L3c:** Tame Moser product estimate on `H^r(𝕋²)` for `r ≥ 2` (15-line Cauchy–Schwarz on Fourier modes):
`‖(u · ∇) w‖_{H^r}² ≤ C_r (‖u‖_{H²}² ‖w‖_{H^{r+1}}² + ‖u‖_{H^r}² ‖w‖_{H³}²)`. -/
theorem advectMode_tame_bound (r : ℕ) (hr : 2 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ u w : Mode2, MemH (r + 1 : ℝ) u → MemH (r + 1 : ℝ) w →
      MemH (r : ℝ) (advectMode u w) ∧
      sobolevNormSq (r : ℝ) (advectMode u w) ≤
        C * (sobolevNormSq 2 u * sobolevNormSq (r + 1 : ℝ) w +
             sobolevNormSq (r : ℝ) u * sobolevNormSq 3 w) := by
  sorry

/-! ## L4. 2D periodic Ladyzhenskaya inequality on `[0, 1)²`

Ready to start at once; zero dependencies. Note the `∫ |f|²` term inside the second factor is
essential on the torus (without it, `f ≡ 1` is a counterexample). -/

/-- **L4:** Periodic Ladyzhenskaya inequality on the unit 2-torus `[0, 1)²`. -/
theorem periodic_ladyzhenskaya_2d :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ClayNavierStokes.Space 2 → ℝ,
      ContDiff ℝ 1 f → ClayNavierStokes.IsOnePeriodic f →
      (∫ x in {x : ClayNavierStokes.Space 2 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, f x ^ 4) ≤
        C * (∫ x in {x : ClayNavierStokes.Space 2 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, f x ^ 2) *
          ((∫ x in {x : ClayNavierStokes.Space 2 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, f x ^ 2) +
           ∫ x in {x : ClayNavierStokes.Space 2 | ∀ i, x i ∈ Ico (0 : ℝ) 1}, ‖fderiv ℝ f x‖ ^ 2) := by
  sorry

/-! ## L5. Exact Galerkin algebraic cancellations on `freqBox N`

Ready to start at once (depends only on definitions in L2/L3). -/

/-- Projected Galerkin nonlinearity `B_N(u, w) = P_N (Leray (advectMode u w))`. -/
noncomputable def galerkinNonlin (N : ℕ) (u w : Mode2) : Mode2 :=
  truncBox N (lerayMode (advectMode u w))

/-- **L5a:** `B_N` preserves reality and divergence-free conditions on `B_N`-supported real modes. -/
theorem galerkinNonlin_preserves (N : ℕ) {u w : Mode2}
    (huS : SupportedIn N u) (hwS : SupportedIn N w)
    (huR : IsRealMode u) (hwR : IsRealMode w) :
    SupportedIn N (galerkinNonlin N u w) ∧
    IsRealMode (galerkinNonlin N u w) ∧
    IsDivFreeMode (galerkinNonlin N u w) := by
  sorry

/-- **L5b:** Exact Galerkin energy cancellation: `Re ∑_{k ∈ B_N} ⟨B_N(u, w)(k), w(k)⟩ = 0`
whenever `u, w` are real, divergence-free, and supported in `B_N`. -/
theorem galerkin_energy_cancel (N : ℕ) {u w : Mode2}
    (huS : SupportedIn N u) (hwS : SupportedIn N w)
    (huR : IsRealMode u) (hwR : IsRealMode w)
    (huD : IsDivFreeMode u) (hwD : IsDivFreeMode w) :
    (∑ k ∈ freqBox N, vecInner (galerkinNonlin N u w k) (w k)).re = 0 := by
  sorry

/-- **L5c:** Exact 2D Galerkin enstrophy cancellation (zero vortex stretching in 2D):
`Re ∑_{k ∈ B_N} |k|² ⟨B_N(u, u)(k), u(k)⟩ = 0` for real divergence-free `u` supported in `B_N`. -/
theorem galerkin_enstrophy_cancel (N : ℕ) {u : Mode2}
    (huS : SupportedIn N u) (huR : IsRealMode u) (huD : IsDivFreeMode u) :
    (∑ k ∈ freqBox N, (freqNormSq k : ℂ) * vecInner (galerkinNonlin N u u k) (u k)).re = 0 := by
  sorry

/-- **L5d:** Exact `H²` top-order cancellation:
`Re ∑_{k ∈ B_N} ⟨B_N(u, Δ u)(k), (Δ u)(k)⟩ = 0` for real divergence-free `u` supported in `B_N`.
This is the exact cancellation that eliminates the `‖u‖_{H²}⁴` Riccati term in L8. -/
theorem galerkin_H2_top_cancel (N : ℕ) {u : Mode2}
    (huS : SupportedIn N u) (huR : IsRealMode u) (huD : IsDivFreeMode u) :
    (∑ k ∈ freqBox N, vecInner (galerkinNonlin N u (laplacianMode u) k) (laplacianMode u k)).re = 0 := by
  sorry

/-! ## L6–L10. Galerkin ODE & Uniform-in-`N` A Priori Bootstrap -/

/-- A Galerkin solution `u : ℝ → Mode2` at truncation `N` with viscosity `ν` and initial modes `u₀`. -/
def IsGalerkinSol (N : ℕ) (nu : ℝ) (u₀ : Mode2) (u : ℝ → Mode2) : Prop :=
  (∀ t ≥ 0, SupportedIn N (u t) ∧ IsRealMode (u t) ∧ IsDivFreeMode (u t)) ∧
  u 0 = truncBox N u₀ ∧
  ∀ t ≥ 0, ∀ k ∈ freqBox N, ∀ i : Fin 2,
    HasDerivWithinAt (fun τ => u τ k i)
      ((nu : ℂ) * laplacianMode (u t) k i - galerkinNonlin N (u t) (u t) k i)
      (Ici 0) t

/-- **L6:** Global existence and uniqueness of the finite-dimensional Galerkin ODE on `[0, ∞)`
(via Picard–Lindelöf + energy bound `L5b`, preventing finite-time blowup). -/
theorem galerkin_global_ode (N : ℕ) {nu : ℝ} (hnu : 0 < nu) {u₀ : Mode2}
    (hu₀R : IsRealMode u₀) (hu₀D : IsDivFreeMode u₀) :
    ∃ u : ℝ → Mode2, IsGalerkinSol N nu u₀ u := by
  sorry

/-- **L7:** Uniform-in-`N` energy (`H⁰`) and enstrophy (`H¹`, `L²_t H²_x`) bounds from `L5b` and `L5c`. -/
theorem galerkin_energy_enstrophy {nu : ℝ} (hnu : 0 < nu) {u₀ : Mode2} (hu₀ : MemH 1 u₀)
    {N : ℕ} {u : ℝ → Mode2} (hsol : IsGalerkinSol N nu u₀ u) (T : ℝ) (hT : 0 ≤ T) :
    (∀ t ∈ Icc 0 T, sobolevNormSq 1 (u t) ≤ sobolevNormSq 1 u₀) ∧
    (∫ t in Icc 0 T, sobolevNormSq 2 (u t)) ≤
      (1 + T) * sobolevNormSq 1 u₀ + sobolevNormSq 1 u₀ / (2 * nu) := by
  sorry

/-- **L8:** Uniform-in-`N` `L^∞_t H²_x ∩ L²_t H³_x` bound via L4 (periodic Ladyzhenskaya), L5d, and L7. -/
theorem galerkin_H2_bound {nu : ℝ} (hnu : 0 < nu) {u₀ : Mode2} (hu₀ : MemH 2 u₀) (T : ℝ) (hT : 0 ≤ T) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (N : ℕ) (u : ℝ → Mode2), IsGalerkinSol N nu u₀ u →
      (∀ t ∈ Icc 0 T, sobolevNormSq 2 (u t) ≤ M) ∧
      (∫ t in Icc 0 T, sobolevNormSq 3 (u t)) ≤ M := by
  sorry

/-- **L9:** Uniform-in-`N` `L^∞_t H^m_x ∩ L²_t H^{m+1}_x` bound for every `m ≥ 2` by induction on `m`
(using L3c tame product, L8 base case, and linear Grönwall). -/
theorem galerkin_Hm_bound {nu : ℝ} (hnu : 0 < nu) {u₀ : Mode2} (hu₀ : RapidDecay u₀)
    (m : ℕ) (T : ℝ) (hT : 0 ≤ T) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (N : ℕ) (u : ℝ → Mode2), IsGalerkinSol N nu u₀ u →
      (∀ t ∈ Icc 0 T, sobolevNormSq (m : ℝ) (u t) ≤ M) ∧
      (∫ t in Icc 0 T, sobolevNormSq ((m + 1 : ℕ) : ℝ) (u t)) ≤ M := by
  sorry

/-- **L10:** Uniform-in-`N` bounds on arbitrary time derivatives `∂ₜ^j u_N` in `H^m` on `[0, T]`
(differentiating the Galerkin ODE inductively in `j`, using L3c and L9). -/
theorem galerkin_time_deriv_bound {nu : ℝ} (hnu : 0 < nu) {u₀ : Mode2} (hu₀ : RapidDecay u₀)
    (j m : ℕ) (T : ℝ) (hT : 0 ≤ T) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (N : ℕ) (u : ℝ → Mode2), IsGalerkinSol N nu u₀ u →
      ∀ t ∈ Icc 0 T,
        sobolevNormSq (m : ℝ) (fun k i => iteratedDerivWithin j (fun τ => u τ k i) (Ici 0) t) ≤ M := by
  sorry

/-! ## L11–L14. Bridge to Smooth Periodic Fields, Compactness, and Pressure -/

/-- Fourier series evaluation `∑_k u(k) e^{2πi k · x}` as a real vector in `Space 2` (taking `.re`). -/
noncomputable def evalMode (u : Mode2) (x : ClayNavierStokes.Space 2) : ClayNavierStokes.Space 2 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm fun i =>
    (∑' k : Freq, u k i * Complex.exp (2 * Real.pi * Complex.I * ((k 0 : ℂ) * (x 0 : ℂ) + (k 1 : ℂ) * (x 1 : ℂ)))).re

/-- **L11a:** Smooth 1-periodic divergence-free initial data yield rapidly decaying real divergence-free modes
whose Fourier series reproduces `u₀`. -/
theorem initial_data_to_modes {u₀ : ClayNavierStokes.Space 2 → ClayNavierStokes.Space 2}
    (hu₀ : ClayNavierStokes.InitialVelocityConditionPeriodic u₀) :
    ∃ m₀ : Mode2, RapidDecay m₀ ∧ IsRealMode m₀ ∧ IsDivFreeMode m₀ ∧
      ∀ x, evalMode m₀ x = u₀ x := by
  sorry

/-- **L12:** Arzelà–Ascoli + Cantor diagonal extraction across countable `k ∈ ℤ²`:
from a sequence of Galerkin solutions `u_N`, extract a limit trajectory `v̂ : ℝ → Mode2` that is
smooth in time, rapidly decaying in `k` uniformly on compact `[0, T]`, and satisfies the
infinite-mode projected Navier–Stokes ODE for every `k ∈ ℤ²` and `t ≥ 0`. -/
theorem diagonal_limit_modes {nu : ℝ} (hnu : 0 < nu) {u₀ : Mode2}
    (hu₀ : RapidDecay u₀) (hu₀R : IsRealMode u₀) (hu₀D : IsDivFreeMode u₀) :
    ∃ v : ℝ → Mode2,
      (∀ t ≥ 0, RapidDecay (v t) ∧ IsRealMode (v t) ∧ IsDivFreeMode (v t)) ∧
      v 0 = u₀ ∧
      (∀ j m : ℕ, ∀ T ≥ 0, ∃ M : ℝ, ∀ t ∈ Icc 0 T,
        sobolevNormSq (m : ℝ) (fun k i => iteratedDerivWithin j (fun τ => v τ k i) (Ici 0) t) ≤ M) ∧
      ∀ t ≥ 0, ∀ k : Freq, ∀ i : Fin 2,
        HasDerivWithinAt (fun τ => v τ k i)
          ((nu : ℂ) * laplacianMode (v t) k i - lerayMode (advectMode (v t) (v t)) k i)
          (Ici 0) t := by
  sorry

/-- **L13 & L14:** Smooth velocity + explicit Fourier pressure reconstruction:
given the limit mode trajectory `v̂` from L12, define `v(x, t) = evalMode (v̂ t) x` and
`p(x, t)` via `p̂(0, t) = 0`, `p̂(k, t) = -i (k · advectMode(v̂, v̂)(k)) / (2π |k|²)` (`k ≠ 0`).
Then `(v, p)` is a smooth 1-periodic Navier–Stokes solution with viscosity `ν` and force `0`. -/
theorem reconstruct_periodic_solution {nu : ℝ} (hnu : 0 < nu)
    {u₀ : ClayNavierStokes.Space 2 → ClayNavierStokes.Space 2}
    {m₀ : Mode2} (hm₀ : ∀ x, evalMode m₀ x = u₀ x)
    {vHat : ℝ → Mode2}
    (hv_reg : ∀ t ≥ 0, RapidDecay (vHat t) ∧ IsRealMode (vHat t) ∧ IsDivFreeMode (vHat t))
    (hv_init : vHat 0 = m₀)
    (hv_dt : ∀ j m : ℕ, ∀ T ≥ 0, ∃ M : ℝ, ∀ t ∈ Icc 0 T,
      sobolevNormSq (m : ℝ) (fun k i => iteratedDerivWithin j (fun τ => vHat τ k i) (Ici 0) t) ≤ M)
    (hv_ode : ∀ t ≥ 0, ∀ k : Freq, ∀ i : Fin 2,
      HasDerivWithinAt (fun τ => vHat τ k i)
        ((nu : ℂ) * laplacianMode (vHat t) k i - lerayMode (advectMode (vHat t) (vHat t)) k i)
        (Ici 0) t) :
    ∃ v p, ClayNavierStokes.NavierStokesExistenceAndSmoothnessPeriodic nu u₀ 0 v p := by
  sorry

/-! ## L15. Final Assembly: 2D Periodic Global Regularity (Ladyzhenskaya) -/

/-- **L15 (Target theorem):** Every smooth, 1-periodic, divergence-free initial velocity field `u₀`
on `ℝ²` has a smooth, 1-periodic, global-in-time solution `(v, p)` to the unforced 2D Navier–Stokes
equations for every viscosity `ν > 0`. (Uniqueness of `v` is already proved in
`LeanBoard.Proofs.PeriodicUniqueness`.) -/
theorem ns2d_global_regularity {nu : ℝ} (hnu : 0 < nu)
    {u₀ : ClayNavierStokes.Space 2 → ClayNavierStokes.Space 2}
    (hu₀ : ClayNavierStokes.InitialVelocityConditionPeriodic u₀) :
    ∃ v p, ClayNavierStokes.NavierStokesExistenceAndSmoothnessPeriodic nu u₀ 0 v p := by
  obtain ⟨m₀, hdec, hreal, hdiv, heval⟩ := initial_data_to_modes hu₀
  obtain ⟨vHat, hv_reg, hv_init, hv_dt, hv_ode⟩ := diagonal_limit_modes hnu hdec hreal hdiv
  exact reconstruct_periodic_solution hnu heval hv_reg hv_init hv_dt hv_ode

end LeanBoard.Drafts.NS2D
