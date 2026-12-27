# Adversarial Audit: `spin_grows_smooth` (Row O)

- **Date:** 2026-12-27
- **Auditor:** Antigravity (`macuahuitl/lean-5`)
- **Target:** `origin/work/4149-grow` (`10e7b905`), three files: `lean/LeanBoard/HeightIndep/SpinGrows.lean`, `lean/LeanBoard/Statements/SpinGrowsSmooth.lean`, `lean/LeanBoard/Proofs/SpinGrowsSmooth.lean` (plus dependencies `HeightIndep/Test.lean`, `Defs/Curl.lean`, `BKM/CurlTest.lean`, `Defs/ClayNavierStokes.lean`, `Statements/BealeKatoMajda.lean`, `Statements/PlaneMaxSpin.lean`).
- **Verdict:** **SOUND** — no logical, sign, domain, smoothness, periodicity, or bound flaw found. Two minor non-blocking docstring wording nits are noted below.

## Static & Docstring Parity Checks

- Grepped `10e7b905` for `sorry`, `axiom`, `native_decide`, `admit` across `lean/LeanBoard/Proofs/SpinGrowsSmooth.lean`, `lean/LeanBoard/HeightIndep/SpinGrows.lean`, `lean/LeanBoard/HeightIndep/Test.lean`, and `lean/LeanBoard/Defs/Curl.lean`: **clean (0 hits)**.
- Docstrings in `Statements/SpinGrowsSmooth.lean` and `Proofs/SpinGrowsSmooth.lean` are **byte-for-byte identical**.
- No degenerate/vacuous witness is possible: `v = 0` and any constant `v = c` fail `4π² t ≤ ‖curl (v · t) x‖` for `t > 0`.

## Attack Vectors Checked

1. **All conditions of `NavierStokesExistenceAndSmoothnessPeriodic 0 u₀ 0 v p`:**
   - Witness: `stretch(x, t) = (sin(2π x₁), 0, sin(2π(x₀ - t sin(2π x₁))))`, `p(x, t) = 0`, `ν = 0`, `f = 0`, `u₀ = stretch · 0`.
   - `initial_condition`: `rfl`.
   - `velocity_smooth` and `pressure_smooth`: `ContDiff ℝ ∞` on all of `Space 3 × ℝ`, hence `ContDiffOn ℝ ∞` on `univ ×ˢ Ici 0`.
   - `isOnePeriodic_velocity` and `isOnePeriodic_pressure`: period 1 in `x₀` (`2π(x₀ + 1 - c) = 2π(x₀ - c) + 2π`), `x₁` (`sin(2π(x₁ + 1)) = sin(2π x₁)`), and `x₂` (independent of `x₂`); `p = 0` is trivially 1-periodic.
   - `div_free`: `∂₀ v₀ = 0`, `∂₁ v₁ = 0`, `∂₂ v₂ = 0`, sum is `0`.
   - `navier_stokes`:
     - component 0: `∂_t(sin 2πx₁) + 0 = 0`;
     - component 1: `0 + 0 = 0`;
     - component 2: `∂_t v₂ = -2π sin(2π x₁) cos(2π(x₀ - t sin 2π x₁))` and `(v · ∇) v₂ = v₀ ∂₀ v₂ = +2π sin(2π x₁) cos(2π(x₀ - t sin 2π x₁))`, summing to `0`.

2. **Signs of `curl (stretch · t) x`:**
   - Checked against `Defs/Curl.lean` (`(∂₁v₂ - ∂₂v₁, ∂₂v₀ - ∂₀v₂, ∂₀v₁ - ∂₁v₀)`) and `BKM/CurlTest.curl_rotation` (`curl (a × x) = 2a`, standard right-handed curl).
   - With `c₁ = cos(2π(x₀ - t sin(2π x₁)))` and `c₂ = cos(2π x₁)`:
     - component 0: `∂₁ v₂ - ∂₂ v₁ = -4π² t c₁ c₂ - 0 = -4π² t c₁ c₂`;
     - component 1: `∂₂ v₀ - ∂₀ v₂ = 0 - 2π c₁ = -2π c₁`;
     - component 2: `∂₀ v₁ - ∂₁ v₀ = 0 - 2π c₂ = -2π c₂`.
   - All three components and signs match `SpinGrows.lean` (`stretch_curl`).

3. **Both bounds at `t = 0` and `t > 0`:**
   - Exact supremum over `x` is attained at `x = 0` (where `c₁ = c₂ = 1`): `‖curl (stretch · t) 0‖ = √(16π⁴ t² + 8π²)`.
   - **Lower bound** `4π² t ≤ ‖curl (stretch · t) 0‖` (`stretch_spin`): at `t = 0`, `0 ≤ 2√2 π ≈ 8.886`; for all `t > 0`, `4π² t < √(16π⁴ t² + 8π²)`.
   - **Upper bound** `‖curl (stretch · t) x‖ ≤ 4π² (t + 1)` (`stretch_spin_le`): `‖curl‖² ≤ 16π⁴ t² + 8π²` while `(4π²(t + 1))² = 16π⁴ t² + 32π⁴ t + 16π⁴`. The gap `32π⁴ t + 8π²(2π² - 1)` is strictly positive for all `t ≥ 0` (at `t = 0`, `2√2 π ≈ 8.886 ≤ 4π² ≈ 39.478`).
   - Neither bound is claimed sharp; both hold strictly for all `t ≥ 0`.
   - Supporting bounds: `stretch_speed_le` (`‖stretch x t‖ ≤ 2`, exact sup `√2` since `sin² + sin² ≤ 2`) and `spin_passes_every_bound` (`T = (|M| + 1) / (4π²) ≥ 0`) both check out.

4. **Integral criterion (`criterion_not_touched`):**
   - `b(t) = 4π²(t + 1)` is continuous on `ℝ`, hence `IntegrableOn b (Ico 0 T)` for every `T : ℝ` (vacuously for `T ≤ 0`, bounded interval for `T > 0`).
   - `∀ t ∈ Ico 0 T, ∀ x, ‖curl (stretch · t) x‖ ≤ b t` follows immediately from `stretch_spin_le ht.1`, matching the `hb` and `hω` hypotheses of `ClayNavierStokes.beale_kato_majda` verbatim.

5. **Docstring sentence-by-sentence audit (`Statements/SpinGrowsSmooth.lean`):**
   - Title & summary sentences match `spin_grows_smooth`, `spin_passes_every_bound`, `stretch_spin_le`, `stretch_speed_le`, `criterion_not_touched`, `plane_max_spin`, and the Clay prize disclaimer.
   - **Nit 1 (non-blocking wording):** *"The criterion of Beale, Kato and Majda (`beale_kato_majda`) says it exactly: a flow goes on smoothly as long as the integral of its greatest spin, up to that time, is finite."* The formalized `beale_kato_majda` (`Statements/BealeKatoMajda.lean`) is a one-way sufficient condition with an integrable majorant `b` (no "only if" blow-up converse and no `⨆_x`). Writing *"says that a flow goes on smoothly whenever..."* avoids implying an iff.
   - **Nit 2 (non-blocking clarity):** *"At the time `t` its spin is at least `4π²t` at some place, and nowhere more than `4π²(t + 1)`."* Accurate (`t ≥ 0` is inherited from *"for all times from 0 on"* in the preceding sentence); writing *"At every time `t ≥ 0`"* makes the quantifier self-contained.
