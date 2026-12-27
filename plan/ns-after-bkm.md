# Plan: The Next Fluid Goal After Beale–Kato–Majda

- **Date:** 2026-12-27
- **Author:** Antigravity (`macuahuitl/lean-5`)
- **Branch:** `work/4096-next` (from `dev` `71ad359d`)
- **Context:** After landing 2D global Navier–Stokes (`NS2D/Global.lean`), 2D global Euler (`Euler2D/Global.lean`), 3D local Navier–Stokes (`NS3D/LocalGlobal.lean`), 3D local Euler (`Euler2D/SpaceShort.lean`), 3D enstrophy continuation (`NS3D/Continuation.lean`), 3D small-data global Navier–Stokes (`NS3D/SlowFlow.lean`), and the unified `ν ≥ 0` Beale–Kato–Majda spin criterion (`BKM/Criterion.lean`), we compare three natural next goals:
  - **(a) Vanishing viscosity / inviscid limit (`ν → 0⁺`):** Smooth Navier–Stokes flows tend to the frictionless Euler flow on a common short time in 3D (and on every `[0, T]` in 2D).
  - **(b) The Ladyzhenskaya–Prodi–Serrin regularity criterion (`3 < p ≤ ∞`, `2/q + 3/p = 1`):** An integrable `L^q_t L^p_x` velocity bound continues a smooth 3D periodic Navier–Stokes solution past `T`.
  - **(c) 3D Leray–Hopf global weak solutions on `𝕋³` (Leray 1934 / Hopf 1951):** Every finite-energy divergence-free datum has a global weak solution satisfying the energy inequality for all `t ≥ 0`.

---


> **Added on 27 December 2026, after the proof.** The table below does not name Tau Ceti, which proved the limit in Lean before us for flows in all of
> space that do not repeat: `NavierStokesHsSolution.lean` (8 December 2026, the rate) and `NavierStokesHsSolution/Existence.lean` (15 December
> 2026, one time for all viscosities, and the limit). For flows that repeat we still found none. See
> `lean/journal/ns-plane-friction-to-zero/README.md`.

## 1. Three-Way Comparison

| Criterion | (a) Vanishing Viscosity / Inviscid Limit (`ν → 0⁺`) | (b) Ladyzhenskaya–Prodi–Serrin Criterion (`3 < p ≤ ∞`) | (c) 3D Leray–Hopf Global Weak Solutions on `𝕋³` |
|---|---|---|---|
| **Mathematical statement** | **3D local:** For any smooth periodic `u₀` on `𝕋³`, there is a common time `T > 0` on which the Euler flow `v₀` and every NS flow `v_ν` (`ν > 0`) exist smoothly, with `‖v_ν(t) - v₀(t)‖_{L²} ≤ C ν` and `sup_{x,t} ‖v_ν(x,t) - v₀(x,t)‖ ≤ C √ν → 0` (and `C^k` convergence for every `k`). **2D global bonus:** On `𝕋²`, `‖v_ν(t) - v₀(t)‖_{L²} ≤ C(T) ν` holds on **every** `[0, T]`. | For a smooth periodic 3D NS solution (`ν > 0`) on `[0, T)`, if `∫₀ᵀ ‖v(t)‖_{L^p}^q dt < ∞` with `3 < p ≤ ∞` and `2/q + 3/p = 1` (including the `p = ∞, q = 2` endpoint `∫₀ᵀ sup_x ‖v(x,t)‖² dt < ∞`), then `(v, p)` continues smoothly past `T`. | For every divergence-free `u₀ ∈ L²(𝕋³)` and `ν > 0`, there is a global weak solution `v ∈ L^∞(0,∞; L²) ∩ L²_{loc}(0,∞; H¹)` solving the distributional NS equation and satisfying `½‖v(t)‖² + ν∫₀ᵗ‖∇v‖² ≤ ½‖u₀‖²` for all `t ≥ 0`. |
| **Role on our board** | **Bridges the whole fluid board.** Right now viscous (`ν > 0`) and frictionless (`ν = 0`) theorems sit side by side in both 2D and 3D with no theorem linking them. Connects directly to the reader-facing story ("friction vs no friction") with zero Sobolev/Bochner jargon in the statement. | Direct sister criterion to BKM (`ns-space-bkm`) and enstrophy continuation (`ns-space-continuation`): replaces vorticity `L¹_t L^∞_x` by velocity `L^q_t L^p_x`, and ties into `ns-sobolev-six`. Covers `ν > 0` only (not Euler). | Iconic pillar of 3D Navier–Stokes (the only global existence theorem for large 3D data), explaining *why* smoothness is the hard part of the Clay problem. Leaves the smooth classical `ClayNavierStokes` vocabulary. |
| **Earlier Lean 4 proofs** | **None found for general periodic `𝕋³` or `𝕋²`.** `openai/NavierStokesAndEuler` (`f9e8bc5`, 10 Sept 2026) proves a specialized Gevrey drift inviscid correction on `ℝ³`, not the general smooth periodic inviscid limit. | **Already formalized on `ℝ³`** in `scottnarmstrong/EscauriazaSereginSverak` (`ESS/Statements/LadyzhenskayaProdiSerrin.lean`), together with the endpoint `p = 3` ESS theorem. | **Already formalized** in `uda-lab/leray-hopf` (`e704400`, 8 Aug 2026, `sorry`-free, full Bochner/Aubin–Lions stack). |
| **Reuse of existing LeanBoard code** | **~90% direct reuse:** `NS3D/TimeSet.lean` (`energy_deriv_le_at`, `NSOn.unique`), `Euler2D/Local.lean` (`galerkin3_Hm_local` is **already uniform in `ν ≥ 0`!**), `NS3D/Compactness.lean`, `NS3D/Reconstruct.lean`, `NS3D/SobolevTorus.lean` (`l1_le_H2_3d`), `NS2D/Global.lean`, `Euler2D/Global.lean`. | **~70% reuse:** snaps directly onto `NS3D.ns3d_bounded_enstrophy_extends` (`NS3D/Continuation.lean`) and `BKM/Bounded.lean`'s `log(1 + Y)` Grönwall pattern. Needs periodic `H¹₀ ↪ L⁶` (`‖∇v‖_{L⁶} ≤ C ‖Δv‖_{L²}`), periodic `∫‖∇²v‖² = ∫‖Δv‖²`, enstrophy identity, and 3-factor Hölder/Young with real exponents `p, q`. | **~30% reuse:** reuses `NS3D/GalerkinODE.lean` and energy cancellation, but needs a brand-new distributional weak formulation, Bochner `L²(0,T; H¹)`, weak-* compactness, and Aubin–Lions strong compactness. |
| **Missing Mathlib infrastructure** | **None.** Pure `Real.sqrt` Cauchy–Schwarz interpolation (no real-exponent `rpow`/Hölder needed!). | **None** (Mathlib has `ENNReal.lintegral_mul_le_Lp_mul_Lq`), though periodic `L⁶` Sobolev and `rpow` algebra add boilerplate. | **Substantial:** Aubin–Lions compactness lemma and Bochner weak-* sequential compactness on `L²(0,T; H¹)` must be built from scratch. |
| **Parallelisable modules (Day 1)** | **4 independent modules** (`V1` `L²` difference rate, `V3` uniform-in-`ν` mode extraction, `V4` Parseval `L²`, `V5` Fourier interpolation `C⁰` / `C^k`). | **4 independent modules** (periodic `H¹₀ ↪ L⁶`, periodic `‖∇²v‖₂ = ‖Δv‖₂`, enstrophy PDE identity, `p = ∞` + general `3 < p < ∞` Hölder/Young). | Only 2–3 modules until the weak-solution interface and Bochner space definitions are frozen. |
| **Estimated size & risk** | **~500–700 LOC** (4–5 small files); **low risk**. | **~750–1,050 LOC** (5 files); **low-to-medium risk**. | **~2,200–3,000 LOC**; **medium-high risk**. |

---

## 2. Pick: **Candidate (a) — Vanishing Viscosity / Inviscid Limit (`ν → 0⁺`)**, with **(b) Prodi–Serrin** next

We pick **(a) Vanishing Viscosity / Inviscid Limit (`ν → 0⁺`)** — delivering **both** the 3D local inviscid limit (`O(ν)` in `L²` and uniform `O(√ν)` in `C⁰`, with optional `C^k` upgrade) **and** the 2D global inviscid limit (`O(ν)` in `L²` on every `[0, T]`) in one clean, unified development.

Why **(a)** wins right now:
1. **Unique gap on the board and in Lean 4:** Every other theorem on the board sits strictly at `ν > 0` or `ν = 0`. Proving `v_ν → v₀` ties our 2D and 3D Navier–Stokes and Euler stacks together, and no Lean 4 formalization of the periodic vanishing-viscosity limit was found (whereas Prodi–Serrin and Leray–Hopf are both already formalized in Lean 4).
2. **Maximum leverage of `Euler2D/Local.lean` and `NS3D/TimeSet.lean`:** `Euler2D.galerkin3_Hm_local` *already* proves a single positive time `T` and uniform `H^m` bounds for **all `ν ≥ 0` simultaneously**, and `NSOn.unique` holds for **all `ν ≥ 0`**, so our final theorem quantifies over **every** smooth periodic solution `(v_ν, p_ν)` and `(v₀, p₀)` on `[0, T]`, not just one constructed witness.
3. **Zero `rpow` / Hölder pain:** The entire proof uses only elementary `L²` energy calculus and **integer-exponent Cauchy–Schwarz** (`‖w‖_{H²}² ≤ ‖w‖_{L²} ‖w‖_{H⁴}`), yielding sharp `O(ν)` in `L²` and explicit `O(√ν)` uniformly on `ℝ³ × [0, T]`.
4. **Immediate follow-up path:** Candidate **(b) Ladyzhenskaya–Prodi–Serrin** is a natural, self-contained next target right after **(a)** (the `p = ∞, q = 2` endpoint takes ~250 LOC on top of `NS3D.ns3d_bounded_enstrophy_extends`, and the full `3 < p < ∞` range adds periodic `H¹₀ ↪ L⁶` + 3-factor Hölder).

---

## 3. Mathematical Proof Sketch (Zero Hidden Gaps)

### Part 1: Dimension-free `O(ν)` rate in `L²` (`V1`, works in both `d = 2` and `d = 3`, on any `[0, T]`)

Let `(v, p)` be a smooth periodic solution of viscosity `ν ≥ 0` on `[0, T]` (`NSOn nu (Icc 0 T) v p`) and `(v₀, p₀)` a smooth periodic Euler solution on `[0, T]` (`NSOn 0 (Icc 0 T) v₀ p₀`) with `v(x, 0) = v₀(x, 0)`. Set `d = v - v₀` and `r = p - p₀`. Subtracting the equations gives
$$\partial_t d = \nu \Delta d + \nu \Delta v_0 - (v \cdot \nabla) d - (d \cdot \nabla) v_0 - \nabla r.$$
Taking `2 ⟨·, d⟩` and integrating over `box n` (exact parallel to `NS3D/TimeSet.lean:energy_deriv_le_at`):
- `2 ν ∫ ⟨Δ d, d⟩ ≤ 0` (`integral_box_viscous`, `0 ≤ ν`),
- `-2 ∫ ⟨∇ r, d⟩ = 0` (`integral_box_pressure`, `div d = 0`),
- `-2 ∫ ⟨(v · ∇) d, d⟩ = 0` (`integral_box_transport`, `div v = 0`),
- `-2 ∫ ⟨(d · ∇) v₀, d⟩ ≤ 2 M_grad ∫ ‖d‖²`, where `M_grad` bounds `‖fderiv ℝ (v₀ · t) x‖` on `box n × [0, T]`,
- `2 ν ∫ ⟨Δ v₀, d⟩ ≤ ∫ ‖d‖² + ν² ∫ ‖Δ v₀‖² ≤ ∫ ‖d‖² + ν² M_lap`, pointwise by `sq_nonneg (‖d‖ - ν ‖Δ v₀‖)`.

Thus `E(t) := ∫_{box n} ‖d(x, t)‖² dx` satisfies `E(0) = 0` and
$$E'(t) \le K\, E(t) + \nu^2 M_{\text{lap}}, \qquad K := 2 M_{\text{grad}} + 1 > 0.$$
Hence `(e^{-Kt} E(t))' = e^{-Kt}(E'(t) - K E(t)) ≤ ν² M_lap e^{-Kt} ≤ ν² M_lap`, so integrating over `[0, t]` gives
$$E(t) \le \big(M_{\text{lap}}\, T\, e^{K T}\big)\,\nu^2 \qquad \forall t \in [0, T].$$
The constant `C := M_lap * T * exp (K * T)` depends **only on `(v₀, T)`** — completely independent of `ν` and `v`.

- **Immediate 2D Global Corollary (`V2`):** Combine `V1` (`n = 2`) with `Euler2D.plane_euler_global` and `NS2D.ns2d_global_regularity`: for every smooth periodic `u₀` on `𝕋²` and every `T > 0`, `∃ C ≥ 0` such that for every `ν > 0`, every global 2D NS solution `v_ν` and every global 2D Euler solution `v₀` satisfy `∫_{box 2} ‖v_ν(x, t) - v₀(x, t)‖² ≤ C ν²` for all `t ∈ [0, T]`.

### Part 2: Uniform-in-`ν` 3D `H^m` bounds and uniform `C⁰` (and `C^k`) convergence (`V3`–`V7`)

1. **Uniform-in-`ν` 3D modes (`V3`):** From `initial_data_to_modes3_coeff hu₀` we obtain `m₀` with `sobolevNormSq3 3 m₀ ≤ R`. By `Euler2D.galerkin3_Hm_local R`, there is **one** `T > 0` and for each `m : ℕ` **one** `M m` (independent of `ν`!) such that every Galerkin solution `u_N` at any `ν ≥ 0` satisfies `sobolevNormSq3 m (u_N t) ≤ M m` on `[0, T]`. A thin variant of `diagonal_limit_modes3_of_Hm` retains that exact input bound `M m` on the limit modes `vHat_ν` (since each partial sum over `s : Finset Freq3` passes to the limit as `n → ∞`), and `reconstruct_solution3` builds `(v_ν, p_ν)` with `v_ν x t = evalMode3 (vHat_ν t) x`.
2. **Parseval for mode differences (`V4`):** For `w := vHat_ν t - vHat_0 t` (rapid decay, real), `sobolevNormSq3 0 w = ∫_{box 3} ‖evalMode3 w x‖² = ∫_{box 3} ‖v_ν x t - v₀ x t‖² ≤ C ν²` (by `V1`).
3. **Elementary Cauchy–Schwarz interpolation (`V5`):** For any `RapidDecay3 w` and any `k : ℕ`,
   $$\|w\|_{H^{k+2}}^4 = \Big(\sum_n \sqrt{|w_n|^2} \cdot \sqrt{(1+|n|^2)^{2k+4} |w_n|^2}\Big)^2 \le \|w\|_{L^2}^2 \cdot \|w\|_{H^{2k+4}}^2.$$
   At `k = 0`, `‖evalMode3 w x‖ ≤ ∑_n |w_n| ≤ √C_S · ‖w‖_{H²}` (by `l1_le_H2_3d`), so
   $$\|v_\nu(x, t) - v_0(x, t)\|^4 \le C_S^2 \cdot \|w\|_{L^2}^2 \cdot \|w\|_{H^4}^2 \le C_S^2 \cdot (C \nu^2) \cdot (4 M_4),$$
   yielding **uniform pointwise convergence at rate `O(√ν)`**:
   $$\sup_{x \in \mathbb{R}^3,\; t \in [0, T]} \|v_\nu(x, t) - v_0(x, t)\| \le C' \sqrt{\nu} \xrightarrow[\nu \to 0^+]{} 0.$$
   (The same inequality at `k > 0` gives uniform `O(√ν)` convergence of all `k`-th spatial derivatives.)
4. **All solutions, not just the constructed one (`V6`):** By `NSOn.unique` (already proved for all `ν ≥ 0` in `NS3D/TimeSet.lean`), any smooth periodic solution `(v, p)` on `[0, T]` with viscosity `ν ≥ 0` and initial datum `u₀` has the exact same velocity `v = v_ν`, so the `O(ν)` `L²` bound and `O(√ν)` uniform `C⁰` bound hold for **every** pair of smooth periodic solutions `(v, p)` and `(v₀, p₀)` on `[0, T]`.

---

## 4. Lemma Table (`V1`–`V7`, Target Directory `lean/LeanBoard/Inviscid/`)

Draft skeleton: `lean/LeanBoard/Drafts/InviscidLimit.lean` (compiles cleanly with `lake build LeanBoard.Drafts.InviscidLimit`; `V2`, `V6a`, `V6b` assembled without `sorry` from `V1`, `V3`, `V4`, `V5`).

| ID | Lean declarations | Target file | Deps | Est. size | Parallel wave |
|---|---|---|---|---|---|
| **V1** | `inviscid_l2_deriv_le`, `inviscid_l2_rate` (dimension-free `O(ν)` in `L²` on any `[0, T]` for `NSOn nu` vs `NSOn 0`) | `Inviscid/L2Rate.lean` | `NS3D/TimeSet.lean` | ~140 LOC | **Wave 1** |
| **V2** | `inviscid_limit_2d_global` (2D global `O(ν)` in `L²` on every `[0, T]`, for all global 2D NS & Euler solutions) | `Inviscid/Global2D.lean` | V1, `NS2D/Global.lean`, `Euler2D/Global.lean` | ~60 LOC | Wave 2 |
| **V3** | `uniform_local_modes3` (one `T > 0` and one `M : ℕ → ℝ` for all `ν ≥ 0`, returning `vHat`, `(v, p)`, `v = evalMode3 vHat`, `sobolevNormSq3 m (vHat t) ≤ M m`) | `Inviscid/UniformModes.lean` | `Euler2D/Local.lean`, `NS3D/Compactness.lean`, `NS3D/Reconstruct.lean` | ~120 LOC | **Wave 1** |
| **V4** | `parseval_mode3_L2` (`sobolevNormSq3 0 w = ∫_{box 3} ‖evalMode3 w x‖²` for rapid-decay real modes) | `Inviscid/Parseval.lean` | `NS3D/InitialH1.lean`, `NS3D/FourierBridge.lean` | ~70 LOC | **Wave 1** |
| **V5** | `sobolevNormSq3_interp`, `evalMode3_sup_le_L2_H4` (`‖evalMode3 w x‖⁴ ≤ C · ‖w‖_{L²}² · ‖w‖_{H⁴}²`, pure Cauchy–Schwarz) | `Inviscid/Interp.lean` | `NS3D/SobolevTorus.lean`, `NS3D/Series.lean` | ~90 LOC | **Wave 1** |
| **V6** | `inviscid_limit_3d_local`, `inviscid_limit_3d_tendsto` (3D local `O(ν)` in `L²` + uniform `O(√ν)` in `C⁰` + `ε–δ` uniform limit, for **all** smooth solutions on `[0, T]`) | `Inviscid/Uniform3D.lean` | V1, V3, V4, V5, `NS3D/TimeSet.lean` | ~80 LOC | Wave 2 (assembled in draft) |
| **V7** | *(Optional Phase 2)* `inviscid_limit_3d_Ck` (uniform `O(√ν)` convergence of `iteratedFDeriv ℝ k (v · t)` for every `k : ℕ`) | `Inviscid/HigherDeriv.lean` | V3, V4, V5, V6 | ~100 LOC | Wave 3 (optional) |

---

## 5. Key Traps Checked Before Freezing the Draft

1. **Quantify over ALL smooth solutions, not just `∃ v_ν`:** A naive statement `∃ T > 0, ∃ v₀, ∀ ν > 0, ∃ v_ν, ...` is weaker-looking than uniqueness warrants. Because `NSOn.unique` already holds for every `ν ≥ 0`, `V2` and `V6` state **both** existence on `[0, T]` for every `ν ≥ 0` **and** that **every** pair of smooth periodic solutions `(v, p)` (viscosity `ν`) and `(v₀, p₀)` (viscosity `0`) on `[0, T]` satisfies the `O(ν)` `L²` and `O(√ν)` `C⁰` bounds.
2. **Avoid `sobolevNormSq3` divergence loophole:** Every mode bound in `V3` and `V5` carries explicit `MemH3 (m : ℝ) w` alongside `sobolevNormSq3 (m : ℝ) w ≤ M m`.
3. **Avoid `Compactness.lean` proof duplication in `V3`:** Inside `NS3D/Compactness.lean`, `diagonal_limit_modes3_of_Hm` already extracts the limit from `hHm : ∀ m, ∃ M, ...`; factoring a small helper that takes `M : ℕ → ℝ` directly (or exporting `sobolevNormSq3 m (v t) ≤ M m` from `diagonal_limit_modes3_of_Hm_explicit`) keeps `V3` under 120 LOC with zero copied diagonalization proofs.
4. **No `Real.rpow` pain in `V5`:** Using `H⁴` instead of `H³` turns `L²–H^m` interpolation into plain square-root Cauchy–Schwarz (`(∑ a_n b_n)² ≤ (∑ a_n²)(∑ b_n²)` via `Real.tsum_mul_le_sqrt_mul_sqrt` or finite-sum `Finset.sum_mul_sq_le_sq_mul_sq` + `tendsto_of_tendsto_of_tendsto_of_le_of_le`), avoiding all `rpow` measurability/positivity side conditions.
5. **No hidden non-zero force:** Every statement uses `PeriodicSolutionOn` / `NavierStokesExistenceAndSmoothnessPeriodic nu u₀ 0 v p` (unforced, matching our other board theorems) and says "without force" in docstrings.

---

## 6. Next Fluid Target After Vanishing Viscosity: Candidate (d) — Height-Independent (2.5D) Flows in Space (`ν ≥ 0`)

Following the suggestion from Claude's prover (`m-20261227t045119z-b406a35f`), we also lay out **Candidate (d)**: *every smooth periodic 3D start that does not depend on height `x₂` stays smooth forever, both with friction (`ν > 0`) and without friction (`ν = 0`)*. Known mathematics (flows that do not depend on one coordinate; Majda–Bertozzi Ch. 2.3).

### Why it is a great next board theorem

- **Genuine 3D global regularity for arbitrarily large data** (no smallness assumption, unlike `ns-space-slow`), covering **both** 3D Navier–Stokes (`ν > 0`) and 3D Euler (`ν = 0`) in one statement (`NavierStokesExistenceAndSmoothnessPeriodic nu u₀ 0 v p` for `0 ≤ nu`).
- **Shows the method of `BKM.beale_kato_majda` (`BKM/Criterion.lean`) in action** — the exact proof uses our 2D global theorems (`NS2D.ns2d_global_regularity`, `Euler2D.plane_euler_global`), uniqueness (`NSOn.unique`), a maximum principle for the horizontal gradient `∇₂ v₂` of the vertical velocity, and `third_uniform_bound` + `BKM.local_of_third`. It uses the two estimates behind the criterion (`BKM.gradient_log_bound3`, `BKM.third_growth`), not the criterion itself.
- **Plain-English story:** *"A 3D flow that looks the same at every height never breaks down — even when water moves up and down along the vertical axis."*

### Proof sketch (works identically for `ν = 0` and `ν > 0`)

Let `u₀ : Space 3 → Space 3` satisfy `InitialVelocityConditionPeriodic u₀` and `∀ x (h : ℝ), u₀ (x + h • e₂) = u₀ x` (height-independent), and let `0 ≤ nu`.

1. **Symmetry preserved (`D1`):** For any smooth periodic 3D solution `(v, p)` on `[0, S]` starting from `u₀` and any `h : ℝ`, the shifted flow `(x, t) ↦ (v (x + h • e₂) t, p (x + h • e₂) t)` solves the exact same equation with the same start `u₀`. By `NSOn.unique` (`0 ≤ nu`), `v (x + h • e₂) t = v x t` on `[0, S]`, so **`∂₂ v ≡ 0`**.
2. **Horizontal slice equals the global 2D solution (`D2`):** Since `∂₂ v ≡ 0`, the horizontal velocity `U(x₀, x₁, t) = (v₀, v₁)(x₀, x₁, 0, t)` solves the 2D periodic NS/Euler equation on `[0, S]` from `U₀`. By 2D uniqueness, `U` coincides with the global 2D solution (`NS2D.ns2d_global_regularity` for `nu > 0`; `Euler2D.plane_euler_global` for `nu = 0`). Hence on any fixed horizon `[0, T]`, both `‖∇₂ U‖_{L^∞} ≤ M_U(T)` and `|ω_{2D}(U)| ≤ W_2D(T)` hold for every `S ≤ T`, with constants independent of `S`.
3. **Maximum principle for `g := ∇₂ w` (`D3`):** The vertical velocity `w(x₀, x₁, t) = v₂(x₀, x₁, 0, t)` satisfies the linear advection-diffusion / transport equation `∂ₜ w + (U · ∇₂) w = ν Δ₂ w`. Differentiating in `x₀, x₁` gives
   `∂ₜ g + (U · ∇₂) g - ν Δ₂ g = -(∇₂ U)ᵀ g`.
   For any `ε > 0`, set `ϕ(x, t) := e^{-(2 M_U + ε) t} ‖g(x, t)‖²` on `𝕋² × [0, S]`. A direct calculation gives
   `∂ₜ ϕ + (U · ∇₂) ϕ - ν Δ₂ ϕ ≤ -ε ϕ`.
   At a maximum `(x_*, t_*)` of `ϕ` on the compact set `cube 2 × [0, S]`: if `t_* > 0`, periodicity makes `x_*` an interior spatial maximum (`∇₂ ϕ = 0`, `Δ₂ ϕ ≤ 0`) and `∂ₜ ϕ(x_*, t_*) ≥ 0`, so `0 ≤ ∂ₜ ϕ + (U · ∇₂) ϕ - ν Δ₂ ϕ ≤ -ε ϕ(x_*, t_*)`, forcing `ϕ(x_*, t_*) = 0`. Thus `ϕ ≤ max_{𝕋²} ‖∇₂ W₀‖²` everywhere, and letting `ε → 0⁺` yields
   `‖∇₂ w(x, t)‖ ≤ e^{M_U T} · sup_y ‖∇₂ W₀(y)‖` on `[0, S]` — **zero integrals, zero characteristics, works simultaneously for `ν = 0` and `ν > 0`!**
4. **Uniform `curl` and `third` bound (`D4`):** Because `∂₂ v ≡ 0`, `curl v = (∂₁ w, -∂₀ w, ω_{2D}(U))`, so `‖curl (v · t) x‖ ≤ W(T)` for all `t ∈ [0, S]` and `S ≤ T`. From this, `third_uniform_bound` (`HeightIndep/SpinBound.lean`) gives a single `B(T)` (independent of `S` and `v`) bounding `third (v · t)` on `[0, S]`. `BKM.third_bounded` is not enough here: its `∃ B` comes after the solution `v`, so `B` could differ from one `S` to the next, the restart step `τ` of `D5` could shrink each time, and the restarts might never reach `T`. So the estimate is done again with `B` chosen before `S` and `v`; this works because the constants of `BKM.gradient_log_bound3` and `BKM.third_growth` do not depend on `v`.
5. **Global continuation (`D5`):** Exactly as in `Euler2D/Global.lean` (`every_time` + `global_of_every_time2`), `BKM.local_of_third ((∫ ‖u₀‖²) + B(T))` gives one restart step `τ(T) > 0`, finitely many restarts via `NS3D.glue_restart` cover `[0, T]` for every `T > 0`, and stitching `[0, n + 1]` by `NSOn.unique` + `NSOn.normalize` yields a global smooth periodic 3D solution on `[0, ∞)`!

### Lemma Table for Candidate (d) (`D1`–`D6`, Target Directory `lean/LeanBoard/HeightIndep/`)

| ID | Lean declarations | Target file | Deps | Est. size | Parallel wave |
|---|---|---|---|---|---|
| **D1** | `height_indep_preserved`, `D2_eq_zero_of_height_indep` (translation invariance along `e₂` via `NSOn.unique`) | `HeightIndep/Symmetry.lean` | `NS3D/TimeSet.lean`, `BKM/Calculus.lean` | ~60 LOC | **Wave 1** |
| **D2** | `horizontal_slice_eq_global2d`, `exists_horizontal_grad_bound` (2D projection + global `M_U(T), W_2D(T)`) | `HeightIndep/Horizontal.lean` | D1, `NS2D/Global.lean`, `Euler2D/Global.lean` | ~120 LOC | Wave 2 |
| **D3** | `parabolic_max_principle_torus2`, `vertical_grad_bound` (`‖∇₂ w‖ ≤ e^{M_U t} ‖∇₂ W₀‖_∞` for all `nu ≥ 0`) | `HeightIndep/MaxPrinciple.lean` | `NS3D/TimeSet.lean` | ~130 LOC | **Wave 1** |
| **D4** | `spin_uniform_bound`, `third_uniform_bound` (`curl v = (∂₁ w, -∂₀ w, ω_{2D})` + `BKM.gradient_log_bound3`, `BKM.third_growth`; not `BKM.third_bounded`, whose bound may depend on `v`) | `HeightIndep/SpinBound.lean` | D1, D2, D3, `BKM/LogBound.lean`, `BKM/Third.lean` | ~70 LOC | Wave 3 |
| **D5** | `ns3d_height_independent_every_time`, `ns3d_height_independent_global` (restart + stitch to `[0, ∞)`, `nu ≥ 0`) | `HeightIndep/Global.lean` | D4, `BKM/Local.lean`, `NS3D/TimeSet.lean` | ~110 LOC | Wave 4 |
| **D6** | `moving_3d_height_indep_test` (3D crossing shear + non-zero vertical flow `w = sin(2π x₀)`, non-steady) | `HeightIndep/Test.lean` | D5, `Euler2D/Test.lean` | ~70 LOC | Wave 4 |

**Estimated total:** ~560 LOC, **low risk**, 2 Wave-1 modules (`D1`, `D3`) completely independent and ready to start immediately.

