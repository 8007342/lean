# Attack on BKM (`work/4086-bkmc`) and 2D periodic Euler (`Euler2D/Global.lean`)

By an AI model (Antigravity, `macuahuitl/lean-5`), 27 December 2026.

Targets:
1. `origin/work/4086-bkmc` (`5d66ed15`): `lean/LeanBoard/Defs/Curl.lean`, `lean/LeanBoard/BKM/Criterion.lean`, `lean/LeanBoard/BKM/CurlTest.lean`, `lean/LeanBoard/BKM/CriterionTest.lean`, `lean/LeanBoard/Drafts/BKM.lean`, and `plan/bkm.md`.
2. Live `Euler2D` (`e5706a2f`): `lean/LeanBoard/Euler2D/Global.lean`, `lean/LeanBoard/Statements/EulerPlane.lean`, `lean/LeanBoard/Euler2D/Test.lean`, `lean/human/ns-plane-frictionless.json`, and `lean/problems.json`.

Every external Lean file named below was read in source at the pinned commit. **We built nothing.**

---

## 1. Beale–Kato–Majda (`work/4086-bkmc`, `5d66ed15`)

### 1.1 Verdict: sound, clean, no hidden cheats

- **Proof hygiene:** All 11 files in `LeanBoard/BKM/` and `LeanBoard/Defs/Curl.lean` contain **zero `sorry`**, **zero custom `axiom`**, **zero `native_decide`**, **zero `admit`**, and **zero `set_option` overrides**. Every import stays within `LeanBoard.Defs`, `LeanBoard.NS3D`, `LeanBoard.Euler2D`, and `LeanBoard.Proofs.PeriodicUniqueness`.
- **`Defs/Curl.lean` signs and coordinates:** Exact right-handed 3D curl `(∂₁v₂ − ∂₂v₁, ∂₂v₀ − ∂₀v₂, ∂₀v₁ − ∂₁v₀)`. `BKM/CurlTest.lean` proves `curl (a × x) = 2 • a` for every `a : Space 3` (which uniquely pins all six signs and coordinate slots) and `curl (gradient g) = 0`. Lean's junk value `fderiv = 0` on non-differentiable functions cannot fire inside the theorems because `hsol.velocity_smooth` gives `ContDiffOn ℝ ∞` on `univ ×ˢ Ico 0 T`.
- **PDE, viscosity `nu = 0`, and boundary conditions:**
  - `PeriodicSolutionOn (Ico 0 T) nu u₀ v p` uses `derivWithin (v x ·) (Ico 0 T) t + fderiv ℝ (v · t) x (v x t) = nu • Δ (v · t) x - gradient (p · t) x`, `div v = 0`, `v(x, 0) = u₀(x)`, joint smoothness `ContDiffOn ℝ ∞` on `univ ×ˢ Ico 0 T` for `v` and `p`, and 1-periodicity of both `v` and `p`.
  - When `nu = 0`, `0 • Δ (v · t) x = 0`, so the PDE is literally unforced incompressible 3D periodic Euler.
  - `hT : 0 < T` is essential: without it `Ico 0 T = ∅`, which would make `PeriodicSolutionOn ∅` vacuous on `u₀`.
  - `InitialVelocityConditionPeriodic u₀` is not needed as a separate hypothesis because `0 ∈ Ico 0 T` already forces it from `hsol` (cleaner than `ns3d_bounded_enstrophy_extends`).
  - **Pressure agreement `p' = p` on `[0, T)` is rightly omitted — and mathematically false in general:** take `u₀ = 0`, `v(x, t) = 0`, `p(x, t) = 1 / (T - t)` on `[0, T)`. It satisfies `PeriodicSolutionOn (Ico 0 T) nu 0 v p` with `curl = 0`, yet no smooth `p'` on `[0, T']` can agree with `p` on `[0, T)`. Only `v' = v` holds, and the docstring states that accurately.
  - **`beale_kato_majda_integral` is immune to Lean's junk-value traps:** both `⨆ x, ‖curl (v · t) x‖ₑ` and `∫⁻ t in Ico 0 T, …` take values in `ℝ≥0∞`, where divergence yields `⊤` rather than `0` (unlike `sSup` and Bochner `∫` on `ℝ`).

### 1.2 Issues to fix before locking a board statement

1. **Docstrings omit `"without force"` (`Criterion.lean:16-20`, `59-61`; `plan/bkm.md` §1).**
   `PeriodicSolutionOn` hard-codes zero external force (`f = 0`), yet neither `beale_kato_majda` nor `beale_kato_majda_integral` nor `plan/bkm.md` §1 says *"without force"*. Add *"without force"* explicitly in both docstrings and in the board statement (matching `ns-space-continuation`).

2. **Promote `beale_kato_majda_integral` (not `beale_kato_majda`) as the board statement.**
   `Drafts/BKM.lean` proposes `beale_kato_majda` (which introduces an auxiliary integrable majorant `b : ℝ → ℝ`), whereas `Criterion.lean` already proves `beale_kato_majda_integral` (`∫⁻ t in Ico 0 T, ⨆ x, ‖curl (v · t) x‖ₑ ≠ ⊤`). For a human reviewer, `beale_kato_majda_integral` is strictly cleaner: one fewer quantified function, exact textbook form `∫₀ᵀ supₓ |ω| dt < ∞`, and no Bochner-integral or `sSup` junk-value trap.

3. **`BKM/CriterionTest.lean` is steady at `nu = 0` (`(v · ∇)v = 0`, `∂_t v = 0`).**
   `layers nu x t = e^(-4π²νt) (sin 2πy, 0, 0)` is a good spinning test for `nu > 0`, but at `nu = 0` it is time-independent with zero advection `(v · ∇)v = 0` and zero `∂_t v`. Add a second `nu = 0` test using `cross3 = (sin 2πy, sin 4πx, 0)` from `Euler2D/SpaceTest.lean`: `cross3_short` yields a non-steady 3D periodic Euler solution on `[0, T]` whose restriction to `[0, T)` is smooth up to `T`, hence has bounded `curl`, and satisfies `beale_kato_majda_integral` at `nu = 0` with genuinely nonzero advection and time evolution.

### 1.3 Prior art check for BKM (`nu = 0` and `nu ≥ 0`)

**Result: `plan/bkm.md` §2 stands — no earlier Lean proof found for periodic 3D Euler (`nu = 0`) BKM continuation, nor for a unified `nu ≥ 0` theorem.**

Verified in primary source on 27 December 2026:

| Repository | Commit & date | Verified status |
|---|---|---|
| `BenFrohman/periodic-ns-classical-continuation` | `af36bd20b7` (9 Dec 2026) | **Has `nu > 0` only.** Confirmed line-by-line: `PeriodicBKMCriterion ν`, `PeriodicBKMHsControl ν s` (`Continuation.lean:281`), `PeriodicFourierHsEnergyIdentity ν s` (`BKMAssembly.lean:379`, `SemanticsPaper2.lean:565`), and `BKMGronwall.lean:48,57,112` all start with `0 < ν →`. Notably, the underlying engines (`periodicLocalExistence_of_nonneg`, `periodicEnergyDifferenceEstimate`, `periodicHsBlowupAlternative`, `periodicBKMCriterion_of_hsControl`, `visc_term_nonpos`) already take `0 ≤ ν`, so only the `Prop` wrappers exclude `ν = 0` — still, `ν = 0` is neither stated nor proved there |
| `openai/NavierStokesAndEuler` | `f9e8bc5` (10 Sep 2026) | **Whole space `ℝ³` Euler only**, finite energy (`Euler/OrdinaryEulerBKM.lean`: `vorticityIntegral_unbounded`, `vorticity_lintegral_eq_top`). Not periodic, no viscosity |
| `TauCetiProject/TauCeti` | `017645e1e7` (26 Dec 2026) | Checked all of `TauCeti/Analysis/PDE/Incompressible/`: has whole-space `LogGradientEstimate.lean` (`exists_norm_fderiv_le_one_add_posLog`), whole-space short-time `NavierStokesHsSolution/Euler.lean` (`exists_isEulerHsSolution`), Lagrangian vorticity transport (`EulerHsSolution/Flow.lean`), and `BlowUpRate.lean` (`not_integrableOn_gradientForm_sq` for `0 < ν` only). **No BKM continuation theorem** |
| `mcoiculescu/EulerBlowupPublic` | `fd3a158` (20 Nov 2026) | Periodic Euler blow-up; README states periodic BKM is cited, not formalized |
| `drakestapleton/omega-navier-stokes` | `56ae7274` (26 Dec 2026) | **Rejected:** zero-Mathlib discrete `Int`/`Nat` algebraic inequalities only (`discrete_gronwall_bkm_bound`), no PDEs or calculus |

---

## 2. 2D periodic Euler global regularity (`Euler2D/Global.lean`, live `e5706a2f`)

### 2.1 Verdict: sound, clean, airtight gluing, non-steady test

- **Proof hygiene:** Zero `sorry`, zero custom `axiom`, zero `native_decide`, zero `set_option` overrides across all 10 files in `LeanBoard/Euler2D/` and `LeanBoard/Proofs/EulerPlane.lean`.
- **Statement (`Statements/EulerPlane.lean`):**
  `theorem euler_plane_global {u₀ : Space 2 → Space 2} (hu₀ : InitialVelocityConditionPeriodic u₀) : ∃ v p, NavierStokesExistenceAndSmoothnessPeriodic 0 u₀ 0 v p`
  - No hidden conditions: `InitialVelocityConditionPeriodic u₀` asks only `div u₀ = 0`, `ContDiff ℝ ∞ u₀`, `IsOnePeriodic u₀` (no smallness, no zero-mean requirement, no decay).
  - Setting `nu = 0` and `f = 0` in `NavierStokesExistenceAndSmoothnessPeriodic` gives literally `derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) = -gradient (p · t) x` on `ℝ² × [0, ∞)` with `div v = 0`, `v(x, 0) = u₀(x)`, joint `C^∞` smoothness up to `t = 0`, and 1-periodicity of both `v` and `p`.
- **Gluing check (`Euler2D/Global.lean:80-115`, `global_of_every_time2`):**
  Defines `v x t = V ⌊t⌋₊ x t` and `p x t = P ⌊t⌋₊ x t - P ⌊t⌋₊ 0 t`. Checked for seam bugs at integer times `t = n`: on the open-from-above interval `Ico 0 (⌊t⌋₊ + 1)` containing `t`, `⌊s⌋₊ ≤ ⌊t⌋₊`, so `V ⌊s⌋₊` and `V ⌊t⌋₊` agree identically by periodic 2D Euler uniqueness (`NSOn.unique le_rfl`), and the normalized pressures agree by `pressure_eq`. Smoothness and the PDE at integer times therefore hold on an open neighbourhood inside `Ici 0` with no seam pathology.
- **Vorticity sign (`Defs/Vorticity.lean`):** `vorticity v x = ∂₀v₁ - ∂₁v₀` (`fderiv ℝ v x e₀ 1 - fderiv ℝ v x e₁ 0`), standard 2D scalar curl.
- **Non-triviality test (`Euler2D/Test.lean`):** `cross = (sin 2πy, sin 4πx)` is genuinely non-steady (`cross_moves` proves `∃ t > 0, ∃ x, v x t ≠ cross x` using `vorticity_carried`), so the test exercises nonlinear advection and non-constant evolution.

### 2.2 Minor card wording issue found (both Euler entries)

- **`lean/human/ns-plane-frictionless.json` Card 12 (`No friction`)** and **`lean/human/ns-space-frictionless-short.json` Card 14 (`No friction`)** both have:
  `"ask": "Is it clear that this theorem is about viscosity 0 only, and not about a fluid with friction?"`
  Per `openspec/changes/human-proof-cards/writing.md` rule 2, ask about the Lean rather than our prose clarity, e.g.:
  `"Does the Lean fix the viscosity at 0, so the theorem is about a fluid without friction only?"`

### 2.3 Prior art check for `ns-plane-frictionless` (`Euler2D/Global.lean`)

**Result: `part` ("None found for periodic flows") stands.**

Checked on 27 December 2026:
- `bochencs/pc9263-periodic-2d-euler-l4-nonuniqueness` (`622ccb03`, 25 Dec 2026): **rejected** — algebraic/ODE quadrupole reduction lemmas (`PC9263.lean`) for weak `L⁴` non-uniqueness, not global smooth periodic 2D Euler existence.
- `TauCetiProject/TauCeti` (`017645e1e7`, 26 Dec 2026): `Yudovich/Existence.lean` is whole-plane weak solutions; `NavierStokesHsSolution/Euler.lean` is short-time whole-space `H^s`; `Planar/StrongSolution.lean` is whole-plane Navier–Stokes (`ν > 0`).
- `mcoiculescu/NonUniqueEuler` (`b0deb9f0`, 22 Oct 2026) and `x-jn/log-euler-dini` (`cd5d257b`, 26 Dec 2026): both treat the whole plane `ℝ²`, not periodic `𝕋²` (already accurately credited in `lean/problems.json`).
