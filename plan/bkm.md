# Plan: the criterion of Beale, Kato and Majda for smooth periodic flows in space

**Done on 27 December 2026.** On the board as `ns-space-spin`; how it went: `lean/journal/ns-space-spin/README.md`.

- **Date:** 27 December 2026. **Branch:** `work/4086-bkmc`.
- **Draft:** `lean/LeanBoard/Drafts/BKM.lean`. It holds the statements; there `K1` to `K4` have `sorry`, the end proof from them has none.

## 1. Statement

`beale_kato_majda`: a smooth periodic solution without outside force for `0 ≤ t < T`, viscosity `nu ≥ 0`, and a function `b`, integrable on `[0, T)`, with
`‖curl (v · t) x‖ ≤ b t` for all `x`. Then there is a smooth periodic solution up to some `T' > T` with the same velocity before `T`.

- `nu = 0` is Euler, `nu > 0` is Navier–Stokes. One statement, one proof.
- **Against the textbook.** The textbook asks `∫₀ᵀ max |ω| dt < ∞`. The smallest `b` is that maximum, so the condition is the same. Ours
  is weaker in one point: solutions are smooth, not only in `H^s`. It has one direction only. The other one (a smooth solution on
  `[0, T]` has bounded spin) is easy and is not in the statement.
- **New definition:** `ClayNavierStokes.curl` in `Defs/Curl.lean`. There was none for space. Tests: `BKM/CurlTest.lean`.

## 2. Earlier Lean proofs (27 December 2026)

Shallow clones, statements read from the source text. Nothing was built.

| Repository | Commit | What is there |
|---|---|---|
| `BenFrohman/periodic-ns-classical-continuation` | `af36bd2`, 9 Dec 2026 | **Has the case `nu > 0`.** `periodicBKMCriterion` (`BKMFinal.lean`, file since 31 October 2026) is now a theorem without hypotheses: at a finite maximal time the maximum of the spin is not integrable. Smooth periodic flows, Clay's definitions. `PeriodicBKMCriterion ν` begins with `0 < ν`, so Euler is not covered. Local existence and the control of `H³` are proved there for `ν ≥ 0` too or without use of `ν > 0`, so the step to Euler looks small, but we found no such theorem |
| `openai/NavierStokesAndEuler` | `f9e8bc5`, 10 Sept 2026 | **Has Euler on ℝ³**, finite energy: `FiniteLifespan.vorticityIntegral_unbounded` (`Euler/OrdinaryEulerBKM.lean`) and `logarithmic_gradient_bound`. Not periodic, no viscosity |
| `mcoiculescu/EulerBlowupPublic` (arXiv 2611.26772) | `fd3a158`, 20 Nov 2026 | Blow-up for periodic Euler. Its README says that Corollary 8.3 cites the periodic criterion, "which is not formalized" |
| `TauCetiProject/TauCeti` | `017645e1e`, 26 Dec 2026 | The logarithmic estimate on the whole space (`exists_norm_fderiv_le_one_add_posLog`). We found no continuation theorem from it |
| `navindutta/navier-stokes-3d-bkm-lean4` | `4ebd1ab`, 20 Aug 2026 | The name only: a lemma on real numbers that assumes the estimate |
| `BenFrohman/NS_Millennium_Proof`, `BenFrohman/Clay-CD-not-certified` | `a0e808e`, `a2dc46d` | the criterion as a hypothesis, and lemmas on real numbers |
| `antoine-olivier/alpoge-statements-audit`, `AKINTECH-Driven/theorem-b`, `HeliCorgi/ns-mns2-flowmap-bridge` | `b97ae5f`, `36102a6`, `de51848` | no such theorem found |

**Is it still worth doing? Yes, for viscosity 0.** We found no proof for periodic flows without friction, and no statement that covers both
cases. For `nu > 0` Frohman was first, and the page must say so. No "first" claims.

## 3. The proof

1. **`K1`, the logarithm.** `Δvₐ` is a sum of first derivatives of the spin. Take Gaussian means of `f = ∂ⱼvₐ` at the scale `r`.
   - From `r = 0` to `δ`: `f` is Hölder continuous with exponent 1/4, with a constant from `∫|Δf|²`. This comes from the Fourier series.
     So third derivatives in the square mean are enough; the proof in the plane used the maximum of `∇ω`.
   - From `δ` to 6: two integrations by parts, `|F'(r)| ≤ 6 max|ω| / r`. This gives the logarithm.
   - At `r = 6` the mean is at most half of `max|∇v|` and is absorbed. The mean velocity never enters.
2. **`K2`, growth of the third derivatives** `Y = ∑ ∫|∂ᵢ∂ⱼ∂ₖv|²`: `Y' ≤ C max|∇v| Y`. The pressure and the transport vanish, friction has the
   right sign, and the one dangerous term is `∫|∇²v|⁴ ≤ C max|∇v|² Y`, one integration by parts.
3. **`K3`.** `L = 1 + log(1 + Y)` obeys `(log L)' ≤ C (1 + b)`, so `L` stays bounded if `b` is integrable. `b` need not be continuous.
4. **`K4`.** Local existence for `nu ≥ 0` with a time that depends only on energy and `Y` (`galerkin3_Hm_local` gives it).
5. **Join.** Restart close enough to `T`, and glue, as in `NS3D/Continuation.lean`.

## 4. Milestones

| ID | Lean name | File in `BKM/` | State |
|---|---|---|---|
| words | `D`, `adv`, `third` and their rules | `Calculus.lean` | **proved** |
| **K1** | `gradient_log_bound3` | `Gauss.lean`, `Holder.lean`, `LogBound.lean` | **proved** |
| **K2** | `third_growth` | `Third.lean` | **proved** |
| **K3** | `third_bounded` | `Bounded.lean` | **proved** |
| **K4** | `local_of_third` | `Local.lean` | **proved** |
| End | `beale_kato_majda`; also `beale_kato_majda_integral` (textbook form, `∫⁻ ⨆ ‖curl‖ₑ ≠ ⊤`) and `continues_of_bounded_spin` | `Criterion.lean` | **proved** |
| Tests | `curl` of every rigid rotation and of a gradient; an exact flow with spin, for every `nu ≥ 0`; a flow with `nu = 0` that changes (`changing_flow`) | `CurlTest.lean`, `CriterionTest.lean` | **proved** |
