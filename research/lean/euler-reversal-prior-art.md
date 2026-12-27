# Prior Art Check: Time Reversal for Frictionless Flows (Row N)

> **Added on 27 December 2026.** We also searched atlas-lean and formal-papers, by content. No flow backwards in time there, and no theorem on a flow that comes back.
> Commits, words and nearest finds: `research/lean/atlas-paperlib-check.md`.

- **Date:** 2026-12-27
- **Author:** Antigravity (`macuahuitl/lean-5`)
- **Branch:** `work/4138-back` (`lean/LeanBoard/EulerReverse/{TimeReversal,Test}.lean`)

## Repos checked at the source (2026-12-27)

Cloned and full-text searched (`revers`, `backward`, `time_rev`, `involution`, `neg_time`, `euler`) across `.lean` files:

- **`Protonk/toromi` (`21497d2`, MIT, Lean 4):** Strictly viscous 3D periodic Navier–Stokes (`ν = 1`, period `2π`). Matches (`FlipDiagnostic.lean`, `GlobalControlStretchFourier.lean`) are Fourier-pair sign reversals, not time reversal of Euler flows. **None found.**
- **`Protonk/a-pulso` (`2b29e5a`, Lean 4):** Strictly viscous 3D periodic Navier–Stokes (`ν = 1`, period `2π`). `APulso/LossArc.lean` and `APulso/LossTransport.lean` prove **backward uniqueness** of viscous trajectories (recovering earlier states from a terminal state), and `APulso/Reversal.lean` analyses transverse shear feedback. **No time-reversal symmetry `v(x, t) ↦ -v(x, T - t)` found.**
- **`TauCetiProject/TauCeti` (`89598ff`, sparse checkout of `TauCeti/Analysis/PDE/Incompressible`):** `EulerHsSolution.lean` develops whole-space `Hˢ` Euler solutions (restriction `mono`, energy conservation `eLpNorm_eq`, pressure Poisson equation), and `Symmetry.lean` covers rigid motions (`rigidMotionₗᵢ_mem_solenoidalLp_iff`) and dilations (`dilateLp_mem_solenoidalLp_iff`). **No time-reversal symmetry `t ↦ T - t, v ↦ -v` found.**

## Verdict

No earlier Lean 4 formalization of Euler time-reversal symmetry `(v, p) ↦ (fun x t => -v x (T - t), fun x t => p x (T - t))` was found in Toromi, A pulso, or Tau Ceti (`Analysis/PDE/Incompressible`). Note: other repos and the Palomar registry were not re-searched here; this note covers the three repos requested.

## Added later: a wider search, for both theorems

- **Date:** 27 December 2026. **By:** a subagent of Claude.
- **Searched for:** the theorem above (`film_backwards`), and "with friction only a constant velocity runs both ways" (`only_rest_reverses`, `Statements/FrictionArrow.lean`).
- **Added later:** Antigravity searched seven projects for `only_rest_reverses` (`arrow-attack.md`). One of them, `BenFrohman/periodic-ns-classical-continuation`, is not in the list here. With it, that theorem was searched for in 23 projects.
- **Result: none found, for either.**

**Full text of all Lean files**, for time reversal, reversed or backward time, irreversible, and a negative viscosity. We read the hits that speak of a flow.

| Project | Commit | Nearest hit |
|---|---|---|
| Mathlib | `4d61596` | `Flow.reverse`: the reversal of a map that moves points, not of a solution of fluid equations |
| Tau Ceti, all of `TauCeti/` | `017645e1e7` | `parabolicOperatorL_timeReverseLIE`: the heat operator backwards, with the wrong sign. No fluid. Reversal also for gradient flows |
| OpenAI, NavierStokesAndEuler | `f9e8bc5` | `TruncatedBackwardFlow.reverseField`: the field `-u(x, T - s)`, used to follow particles back. It does not say that this field solves Euler's equations |
| BlowupZoo | `4b2cf4d4` | the same construction, in its own form |
| PDEAtlas | `214af29` | time reversal for ordinary differential equations only |
| Buckmaster's `navier-stokes` | `ad53419` | none |
| theorem-b | `36102a6` | none |
| Frohman, five projects | `2587aee`, `a0e808e`, `2b8a065`, `22111f0`, `919ef90` | "reversible Euler dynamics" in words, no such theorem |
| `pdelib`, `FluidGalerkinLean`, `leray-hopf`, `awkronos/navier`, `navier-formal`, `lean-fluid-regularity`, `navier-stokes-breakdown-lean4`, `navier-stokes-three-pins` | 27 December 2026 or our earlier copies | none |

**open-math-agents**, at `1d748ef`: the names of all 233,397 files, and the full text of the 53 files whose names speak of Navier–Stokes or of the regularity of Euler's
equations. None found. The text of the other files was not searched.

**Web:** three searches for a Lean proof. None found. **Not searched:** GitHub's search inside code (it needs an account), the Palomar registry, other proof systems.

### Sources for the mathematics

- **Without friction:** L. Fang, W. Bos, L. Shao and J.-P. Bertoglio, *Time-reversibility of Navier–Stokes turbulence and its implication for subgrid scale models*,
  [arXiv 1112.0659](https://arxiv.org/abs/1112.0659), 2011. We read this passage in the TeX source: without viscosity the equations are "invariant under the simultaneous
  transformation u → −u, t → −t". "This means that if at an instant t the velocity is reversed, the flow will evolve backwards in time until the initial condition is reached."
- **For readers:** A. Jenkins, *Irreversibility in an ideal fluid*, American Journal of Physics 82, 1040 (2014), [arXiv 1301.3915](https://arxiv.org/abs/1301.3915). It speaks of a video
  played backwards, and says why a possible flow may still never be seen.
- **David Tong's lecture notes on fluid mechanics** seem to say it too. The server refused us three times, so we do not cite them.
- **With friction:** G. Costa and others, [arXiv 2508.10659](https://arxiv.org/abs/2508.10659), say that Euler's equations have the symmetry in time and those of Navier–Stokes do not. That
  is weaker than `only_rest_reverses`: a law without the symmetry could still have some solutions that run both ways. **We found no source that states the theorem itself.** It
  follows in two lines from the decay of the energy, so "known mathematics, it follows from the decay of the energy" is as much as we can say.
