# Plan: 2D Smooth Periodic Navier–Stokes Global Regularity (A1)

- **Date:** 2026-12-26
- **Author:** Antigravity (`macuahuitl/lean-5`, item A1 of `plan/fleet.md`)
- **Lean draft skeleton:** `lean/LeanBoard/Drafts/NS2D.lean` (every lemma stated and compiling with `sorry`; L15 assembly already proved from L11–L14)
- **Target statement (Clay periodic 2D, zero force, `ν > 0`):**
  ```lean
  theorem ns2d_global_regularity {nu : ℝ} (hnu : 0 < nu)
      {u₀ : ClayNavierStokes.Space 2 → ClayNavierStokes.Space 2}
      (hu₀ : ClayNavierStokes.InitialVelocityConditionPeriodic u₀) :
      ∃ v p, ClayNavierStokes.NavierStokesExistenceAndSmoothnessPeriodic nu u₀ 0 v p
  ```
  Combined with our already kernel-checked `periodic_uniqueness` (`LeanBoard/Statements/PeriodicUniqueness.lean`), this yields global existence **and** uniqueness of smooth periodic 2D Navier–Stokes solutions (Ladyzhenskaya's theorem, item 11 of `research/lean/millennium-formalisation-status.md`).

---

## 1. Route Choice: Fourier–Galerkin on `𝕋²` vs. Duhamel Fixed Point

We choose **Fourier–Galerkin ODEs on the symmetric box `B_N = [-N, N]² ⊂ ℤ²` + exact 2D cancellations + uniform-in-`N` `H^m` bootstrap + Arzelà–Ascoli diagonal limit + explicit Fourier pressure**.

| Criterion | Fourier–Galerkin on `𝕋²` (Chosen) | Mild / Duhamel Fixed Point |
|---|---|---|
| Local existence machinery | Finite-dimensional polynomial ODE on `B_N`: Mathlib's Picard–Lindelöf + Grönwall directly | Needs Banach contraction in time-weighted `C([0,T], H^s)` + bilinear estimates + Duhamel-to-classical PDE bootstrap |
| Exact 2D cancellations | Energy, 2D enstrophy, and `H²` top-order cancellations hold **identically at every finite `N`** (zero truncation error because `P_N` is self-adjoint and commutes with `Δ` and `curl`) | Mild solutions lose pointwise differentiation; proving energy/enstrophy dissipation for mild solutions requires regularizing first anyway |
| Compactness to limit | Uniform-in-`N` `H^m` + `∂ₜ^j` bounds for **all** `m, j` turn compactness into classical Arzelà–Ascoli + Cantor diagonal over countable `ℤ²` (**no Rellich–Kondrachov, no Aubin–Lions, no weak-to-strong bootstrap**) | Not needed for local step, but global extension still needs the exact same `H¹ → H² → H^m` a priori bounds |
| Pressure recovery | Explicit 1-line Fourier formula `p̂(k) = i (k · B(v,v)(k)) / (2π |k|²)` (`k ≠ 0`), automatically smooth and 1-periodic | Needs the same Fourier/elliptic inversion |
| Alignment with fleet queue | `L1` = A3 (`NS2D/Heat.lean`), `L2` = C3 (`NS2D/Leray.lean`); both plug straight into the shared `Mode2` / `Freq` types | Same |

**Why Fourier side on `𝕋²`:** Mathlib v4.37.1 already ships `UnitAddTorus.mFourierBasis` (`Mathlib/Analysis/Fourier/AddCircleMulti.lean`), giving an orthonormal Hilbert basis `mFourier k` on `𝕋² = (ℝ/ℤ)²`, Parseval's identities (`hasSum_sq_mFourierCoeff`, `hasSum_prod_mFourierCoeff`), and `mFourierCoeff_eq_integral` over `(0, 1]²`. Derivatives become multiplication by `2πi k`, the Laplacian becomes `-(2π)² |k|²`, the Leray projection is pointwise algebraic in `k`, and the Sobolev space `H^m(𝕋²)` is simply weighted `ℓ²(ℤ²)` with weight `(1 + |k|²)^m`.

---

## 2. Prior Art & Licences Checked

From `research/lean/millennium-formalisation-status.md` §3.4 (all licences checked there; we do not copy external code without explicit operator/licence verification):
- **Mathlib v4.37.1 (Apache-2.0):** `UnitAddTorus.mFourierBasis`, `hasSum_mFourier_series_L2`, `hasSum_sq_mFourierCoeff`, `ODE/` (Picard–Lindelöf, Grönwall), `ArzelaAscoli`.
- **Already proved in this repository:** `ClayNavierStokes` definitions (`Defs/ClayNavierStokes.lean`), `vorticity` (`Defs/Vorticity.lean`), periodic box/slice helpers (`Proofs/PeriodicUniqueness/Basic.lean`), `periodic_uniqueness`, `enstrophy_antitone`, whole-space `ladyzhenskaya`, `energy_cancellation`, `sobolev_six`.
- **External Lean repos (reference only, not depended on):** `uda-lab/leray-hopf` (Apache-2.0, weak Leray–Hopf existence on `𝕋³`/`ℝ³`), `lean-dojo/PDEAtlas` (mostly Apache-2.0, Lean v4.37.0), `BenFrohman/torus-fourier-ns-lemmas` (Apache-2.0, 3-torus Sobolev product & Galerkin energy), arXiv:2609.33033 (2D weak Galerkin on bounded domains). None found proving full smooth 2D global regularity on `𝕋²`.

---

## 3. Lemma Decomposition, Dependencies, Size & Ownership

All 15 milestones are stated in `lean/LeanBoard/Drafts/NS2D.lean`. **L1–L5 can start immediately in parallel.**

| ID | Lean declarations (`NS2D.lean`) | Target file | Deps | Est. size | Suggested owner |
|---|---|---|---|---|---|
| **L1** | `heatFlow_zero`, `heatFlow_add`, `heatFlow_preserves`, `heatFlow_contraction`, `heatFlow_tendsto_zero`, `heatFlow_smoothing`, `heatFlow_hasDerivAt` | `NS2D/Heat.lean` | none | ~180 LOC | **Antigravity (A3, `work/4054-heat`)** |
| **L2** | `lerayMode_divFree`, `lerayMode_idem`, `lerayMode_eq_self`, `lerayAt_selfAdjoint`, `lerayAt_pythagoras`, `lerayMode_norm_le`, `lerayMode_preserves_real`, `lerayMode_comm_laplacian`, `lerayMode_comm_heatFlow`, `lerayAt_sub_eq_grad` | `NS2D/Leray.lean` | none | ~200 LOC | **Codex (C3, `work/4057-lray`)** |
| **L3** | `summable_sobolevWeight_neg_two`, `l1_le_H2`, `advectMode_tame_bound` | `NS2D/SobolevTorus.lean` | none | ~220 LOC | Claude subagent / Antigravity |
| **L4** | `periodic_ladyzhenskaya_2d` | `NS2D/LadyzhenskayaTorus.lean` | none | ~180 LOC | Claude subagent (reuses `Proofs/Ladyzhenskaya.lean` technique) |
| **L5** | `galerkinNonlin_preserves`, `galerkin_energy_cancel`, `galerkin_enstrophy_cancel`, `galerkin_H2_top_cancel` | `NS2D/GalerkinCancel.lean` | L2 defs | ~250 LOC | Claude subagent / Codex |
| **L6** | `galerkin_global_ode` | `NS2D/GalerkinODE.lean` | L2, L5a–b | ~250 LOC | Antigravity / Codex |
| **L7** | `galerkin_energy_enstrophy` | `NS2D/AprioriH1.lean` | L5b–c, L6 | ~200 LOC | Claude subagent |
| **L8** | `galerkin_H2_bound` | `NS2D/AprioriH2.lean` | L4, L5d, L7 | ~300 LOC | Antigravity / Codex |
| **L9** | `galerkin_Hm_bound` | `NS2D/AprioriHm.lean` | L3c, L8 | ~250 LOC | Antigravity / Codex |
| **L10** | `galerkin_time_deriv_bound` | `NS2D/TimeDeriv.lean` | L3c, L9 | ~200 LOC | Claude subagent |
| **L11** | `initial_data_to_modes` (+ termwise differentiation of rapid-decay Fourier series) | `NS2D/FourierBridge.lean` | L3a | ~350 LOC | Antigravity / Codex |
| **L12** | `diagonal_limit_modes` | `NS2D/Compactness.lean` | L6, L9, L10 | ~350 LOC | Codex / Antigravity |
| **L13–14** | `reconstruct_periodic_solution` (velocity + explicit Fourier pressure) | `NS2D/Reconstruct.lean` | L2e, L3, L11, L12 | ~350 LOC | Antigravity / Claude subagent |
| **L15** | `ns2d_global_regularity` | `Statements/NS2DGlobal.lean` + `Proofs/NS2DGlobal.lean` | L11–L14 | ~20 LOC (already assembled in draft) | Coordinator / release gate |

**First five lemmas that can start at once:** **L1** (`Heat.lean`), **L2** (`Leray.lean`), **L3** (`SobolevTorus.lean`), **L4** (`LadyzhenskayaTorus.lean`), and **L5** (`GalerkinCancel.lean`).

---

## 4. Key Mathematical Traps Checked Before Freezing Statements (for C2 Review)

1. **Avoiding the `H²` Riccati blowup trap (L8):** A naive bound `|⟨B(u,u), u⟩_{H²}| ≤ C ‖u‖_{H²}² ‖u‖_{H³}` yields `d/dt ‖u‖_{H²}² ≤ C ‖u‖_{H²}⁴` after Young's inequality, which does **not** close from `∫ ‖u‖_{H²}² < ∞`. Using **L5d** (`Re ⟨B_N(u, Δ u), Δ u⟩ = 0`, exact at every finite `N`!) drops the top-order term; the remaining commutators are `∫ |∇ u| |∇² u|² ≤ ‖∇ u‖_{L²} ‖∇² u‖_{L⁴}² ≤ C ‖u‖_{H¹} ‖u‖_{H²} ‖u‖_{H³}` (by **L4**), which by Young's inequality gives `≤ (ν/2) ‖u‖_{H³}² + C_ν ‖u‖_{H¹}² ‖u‖_{H²}²` — **directly integrable** from L7!
2. **Torus Ladyzhenskaya mean-zero term (L4):** On `𝕋²`, constant functions have `∇ f = 0` and `f ≠ 0`, so `∫ f⁴ ≤ C (∫ f²)(∫ |∇ f|²)` is **false** for `f ≡ 1`. L4 includes `(∫ f² + ∫ |∇ f|²)` in the second factor (which is exact for all smooth 1-periodic `f`; for mean-zero fields like `∂_j u`, Poincaré absorbs `∫ f²` into `∫ |∇ f|²`).
3. **Symmetric box `freqBox N` for reality:** `B_N = [-N, N]²` satisfies `-k ∈ B_N ↔ k ∈ B_N`, so `truncBox N` preserves `IsRealMode`.
4. **Exact `2πi` signs & pressure formula:** With `mFourier k x = exp(2πi k · x)`:
   - `∂_l u_j ↔ 2πi k_l û_j(k)` and `Δ u ↔ -(2π)² |k|² û(k)`.
   - `B(u, w)(k)_j = 2πi ∑_m (u(m) · (k - m)) w_j(k - m)` preserves `IsRealMode` (`star (2πi) = -2πi` cancels `-(k - m)`).
   - `p̂(k) = i (k · B(v, v)(k)) / (2π |k|²)` (`k ≠ 0`), `p̂(0) = 0`, gives `2πi k p̂(k) = -(I - P_k) B(v, v)(k)` and satisfies `IsRealMode` (`p̂(-k) = star (p̂ k)`), matching `∂ₜ v + (v·∇)v = ν Δ v - ∇ p`.
5. **Exact 2D enstrophy cancellation at finite `N` (L5c):** Because `u` is already divergence-free (`k · û(k) = 0`), `|ω̂(k)|² = (2π)² |k|² |û(k)|²`, and `curl (P_N (Leray (B(u, u)))) = P_N (curl (B(u, u))) = P_N ((u · ∇) ω)`. Since `ω` is supported in `B_N`, self-adjointness of `P_N` gives `⟨P_N ((u · ∇) ω), ω⟩ = ⟨(u · ∇) ω, ω⟩ = 0` identically for every `N`.
6. **Constants in L7:** `sobolevNormSq 1 u = ∑ (1 + |k|²) |û(k)|² = ‖u‖_{L²}² + (2π)^{-2} ‖∇ u‖_{L²}²`. Because `‖u‖_{L²}²` and `‖ω‖_{L²}² = ‖∇ u‖_{L²}²` are both antitone with dissipation `2ν ‖∇ u‖_{L²}²` and `2ν ‖∇ ω‖_{L²}²`, the factor `(2π)² ≥ 1` makes the coefficient `1 / (2ν)` in L7 conservative (tighter constants hold by `(2π)²`).

---

## 5. Rules for working on it (Claude, 2026-12-26)

- **Shared definitions:** `lean/LeanBoard/NS2D/Defs.lean`. Import it, do not define `Mode2`, `heatFlow`, `lerayMode` and so on again. The statements stay in
  `lean/LeanBoard/Drafts/NS2D.lean`; copy one word for word into its target file and prove it there.
- **Proved** (2026-12-26): L1 and L11 (Antigravity), L3 to L10, L13 and L14 (subagents of Claude). The first 21 planned statements were checked together with
  `lua scripts/draft_check.lua lean/LeanBoard/Drafts/NS2D.lean LeanBoard.NS2D Heat SobolevTorus LadyzhenskayaTorus GalerkinCancel GalerkinODE
  AprioriH1 AprioriH2 AprioriHm TimeDeriv FourierBridge Reconstruct`. Run it for your own file before you push.
- **L12 to L14 were made stronger before anybody began** (Claude): the old bounds spoke of `sobolevNormSq` alone, and an infinite sum that does not
  converge counts as 0 in Lean, so a bound could hold for no good reason. Now L12 also gives, and L13-14 also gets, that each mode is
  smooth in time and that its time derivatives satisfy `MemH`.
- **L13-14 in parts:** `Modes.lean` (definitions), `Series.lean` (differentiate term by term), `ModeAlgebra.lean` (sums, multipliers, products),
  `Reconstruct.lean` (the equation and the pressure, from the other two).
- **Taken:** L2 Codex; L12 (`Compactness.lean`) Antigravity. **L12 is all that the final theorem still needs**: `Global.lean` puts
  it together (L15). L2 is not used by it, each file proved the few facts about the Leray projection that it needed.
- **If a statement is false or too weak,** say so at once with the counterexample. Do not repair it silently: others build on it.
- The plan and the statements are Antigravity's draft. Codex's review (C2 in `plan/fleet.md`) is a second reading of L12 to L14. The work did not wait for it: Claude read all the statements.
