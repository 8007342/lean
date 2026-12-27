# Plan: the plane without friction (2D Euler, global smooth periodic solutions)

- **Date:** 27 December 2026. **Branch:** `work/4081-eulr`.
- **Draft:** `lean/LeanBoard/Drafts/Euler2D.lean`. It compiles; `E1` to `E8` have `sorry`, the end proof from them has none.
- **State:** `E1`, `E2`, `E3` are proved in `lean/LeanBoard/Euler2D/Local.lean`. `E4` to `E8` are open.

## 1. Statement

```lean
theorem plane_euler_global {u₀ : Space 2 → Space 2} (hu₀ : InitialVelocityConditionPeriodic u₀) :
    ∃ v p, NavierStokesExistenceAndSmoothnessPeriodic 0 u₀ 0 v p
```

Clay's definition is right for `nu = 0`. It asks nothing of `nu`; the term `0 • Δ v` is 0, and Euler's equation is left. Clay's
problem is only about `nu > 0`, so the text for readers must say that we use the same definition outside that problem.

## 2. Answer in short

It is worth doing, and it costs less than `plan/ns-next.md` said (4,500 to 6,000 lines, high risk). That estimate assumed singular
integrals and commutator theorems. Neither is needed. About 1,200 lines are left after `E1` to `E3` (443 lines).

## 3. The route

**Not the cut-off waves for the long-time bound, and not vanishing viscosity either.** The cut-off waves serve only for a short
time. The long-time bound is proved for the smooth solution itself, where the maximum of the vorticity is kept.

1. **Short time (`E1` to `E4`).** Without friction the nonlinear term must not lose a derivative. In the sum
   `∑ |k|^2m ⟨(u·∇)u, u⟩` the terms `(k, n)` and `(n, k)` cancel up to the difference of their weights, and that difference is
   small enough. So `y' ≤ C √(H³) y` for every `H^m`, `m ≥ 3`, and the time of existence depends only on the `H³` norm. This is done in
   space, where the compactness lemma and the reconstruction exist for `[0, T]`. A flow in the plane is a flow in space without the
   third direction; by uniqueness it stays one.
2. **Bound on every `[0, T]` (`E5` to `E8`), with maxima only:**
   - the flow carries `ω`, so `|ω| ≤ W` for ever;
   - `|∇v| ≤ C (δ |∇ω| + W (1 + log 1/δ))` for every `δ ≤ 1` (`E6`);
   - with `δ = 1/|∇ω|` this gives `y' ≤ C y (1 + log y)` for `y = max |∇ω|`, so `y` is finite at every time (a double exponential);
   - then `max |∇²ω|` obeys a linear inequality, and bounds the `H³` norm.
3. **Join.** With one bound on `[0, T]`, one restart time serves for all restarts. This part is proved in the draft.

**Why the logarithm needs no singular integrals.** Take Gaussian means of `f = ∂ⱼψ` at the scale `r`. The mean at `r = 0` is `f(x)`, the
mean at a large fixed scale is at most half of `max |∇ψ|` and is absorbed. The change with `r` is `r` times the mean of `Δf = ∂ⱼ∂ₗω`.
One integration by parts bounds it by `max |∇ω|`, two bound it by `2W/r`. Use the first for `r < δ`, the second above.

**Why not `ν → 0`.** It needs the same `E1`, `E5`, `E6`, `E8`, now with extra terms, and also a compactness lemma for another family of
approximations. The route above needs neither.

## 4. Milestones

| ID | Lean name | What exists | Size | Risk | State |
|---|---|---|---|---|---|
| **E1** | `galerkin3_nonlin_Hm` | the `ℓ¹` bound in `NS3D/SobolevTorus` | 443 with E2, E3 | | **proved** |
| **E2** | `galerkin3_Hm_local`, for every `ν ≥ 0`, one time for all `ν` | `barrier_bound`, `gronwall_integral_bound` | | | **proved** |
| **E3** | `euler3_local`: space without friction, short time | compactness and reconstruction, now for `ν ≥ 0` | | | **proved** |
| **E4** | `euler2_local` | Parseval (`InitialH1`), uniqueness for `ν ≥ 0` in every dimension | ~300 | medium: moving between `Space 2` and `Space 3` | open |
| **E5** | `carried_lt_barrier` | compact cube, periodicity lemmas | ~90 | low | open |
| **E6** | `gradient_log_bound` | Gaussian measure and integration by parts on the line, in Mathlib | ~300 | medium: the one new estimate | open |
| **E7** | `vorticity_carried` | symmetry of second derivatives, in Mathlib | ~250 | medium: long, not deep; third derivatives in space and time | open |
| **E8** | `euler2_apriori` | E5, E6, E7, `NSOn.energy_le` | ~250 | low to medium | open |
| End | `extend`, `slice`, `every_time`, `global_of_every_time2`, `plane_euler_global` | `NSOn.glue`, `NSOn.unique` | in the draft | | **proved from E1 to E8** |

Sizes of the open parts are estimates. `E4`, `E5`, `E6`, `E7` do not depend on each other. Start with `E6`: if anything fails, it fails there.

**Traps.** (1) Times stop before the end: `E5`, `E7`, `E8` speak of `[0, S)`, and derivatives in time are taken only inside it.
(2) `E6` has no hypothesis on the size of `ψ`; its proof needs that `∇ψ` has a maximum, which periodicity gives.
(3) The mean velocity is free. No bound may use `max |v|`.

**Changes to existing files** (no old statement changed): `GalerkinODE`, `LocalBootstrap`, `Compactness` and `Reconstruct` in `NS3D/` now
have a general form for `ν ≥ 0`, and the old theorems follow from it.

## 5. A result on the way

`E3` is a theorem of its own: **smooth periodic flows in space without friction exist for a short time.** Together with uniqueness it
gives the counterpart of `ns-space-short-time`. It needs only the step from a smooth start to its waves, which exists.

## 6. Earlier Lean proofs (search of 27 December 2026)

Shallow clones, text search for `vorticity`, `Yudovich`, `Wolibner`, `Biot-Savart`, `Beale-Kato-Majda`, `2D`, `Fin 2`. Nothing was built.

| Repository | Commit | What is there |
|---|---|---|
| `openai/NavierStokesAndEuler` | `f9e8bc5b38` | Euler in **space** on ℝ³: files on local solutions, a logarithmic gradient bound and Beale–Kato–Majda. We found no global theorem in the plane |
| `teddytennant/ns-euler`, `cadamcat/navier-stokes-breakdown-lean4` | `c489a7492f`, `09775a129f` | share file names with the first; nothing on the plane found |
| `choi-hj1/Euler_Nonuniqueness` | `f74556285a` | **Closest.** Euler in the whole plane ℝ², vorticity form, weak solutions. `exists_global_eulerSolution_of_bounded_initialDatum`: a global weak solution for bounded vorticity with compact support (Yudovich's existence). Its main theorem claims two weak solutions with one unbounded start. We found no theorem that a smooth start stays smooth, and nothing periodic |
| `uda-lab/leray-hopf` | `e704400f2f` | nothing on Euler in the plane found |

Mathlib v4.37.1 has none of the names. GitHub repository titles were searched too; code search needs a login and was not used.
So: **we found no earlier Lean proof that smooth flows in the plane stay smooth for ever.** Global weak solutions in the plane and the
logarithmic estimate on ℝ³ exist elsewhere. So we must not say "first global result for Euler in the plane" or "the logarithmic estimate
is new in Lean". Our proof does not use that code. A claim of two solutions for unbounded vorticity does not touch our statement:
a smooth periodic start has bounded vorticity, and `NSOn.unique` proves uniqueness among smooth periodic solutions.
