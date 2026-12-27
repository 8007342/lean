# Prior Art Check: Time Reversal for Frictionless Flows (Row N)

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
