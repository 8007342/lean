# Adversarial Audit: `only_rest_reverses` (`EulerReverse/Friction.lean`)

- **Date:** 2026-12-27
- **Auditor:** Antigravity (`macuahuitl/lean-5`)
- **Target:** `origin/work/4142-film` (`9b13d18a`), `lean/LeanBoard/EulerReverse/Friction.lean` (`reverse_neg_viscosity`, `only_rest_reverses`), plus dependencies `Decay/Rest.lean`, `Decay/Poincare.lean`, `NS3D/TimeSet.lean`, `Defs/PeriodicSolutionOn.lean`, `Proofs/PeriodicUniqueness/ZeroIntegral.lean`, `Proofs/PeriodicUniqueness/IntegralFDeriv.lean`.
- **Verdict:** **SOUND** — no logical, sign, domain, dimension, pressure, or boundary flaw found.

## Static & Dependency Checks

- Grepped `origin/work/4142-film` for `sorry`, `axiom`, `native_decide`, `admit` across `lean/LeanBoard/EulerReverse/`, `lean/LeanBoard/Decay/`, `lean/LeanBoard/NS3D/TimeSet.lean`, and `lean/LeanBoard/Proofs/PeriodicUniqueness/`: **clean (0 hits)**.

## Attack Vectors Checked

1. **Dimensions `n = 0` and `n = 1`:**
   - Formally valid for every `n : ℕ`; no hidden `0 < n` assumption in `Poincare.lean`, `Rest.lean`, `ZeroIntegral.lean`, or `IntegralFDeriv.lean`.
   - `n = 0`: `Space 0` is a `Subsingleton` (every velocity is identically `0`), `box 0` has volume `1` (`volume_pi_pi` over empty `Fin 0`), `Fin 0 → ℤ` has only `k = 0`, and `integral_box_fderiv` uses `i.elim0`. The theorem holds vacuously/trivially (as `EulerReverse/Attack.lean` notes).
   - `n = 1`: `div_free` forces `∂₀ v₀ = 0`, so any smooth periodic divergence-free flow is spatially constant `v(x, t) = c(t)`, and integrating `c'(t) = -∂₀ p(x, t)` over `box 1` with 1-periodic `p` forces `c'(t) = 0`. Thus for `n = 1`, `v` is already constant from `h` alone without needing `hr`. The theorem remains true; non-trivial content begins at `n ≥ 2` (tested on `Space 2` by `reversed_shear_not_ns_any` in `Attack.lean`).

2. **Interval `T > 0` and viscosity `ν > 0`:**
   - `hT : 0 < T` is essential: it supplies `uniqueDiffOn_Icc hT` (so `derivWithin` agrees with the derivative / one-sided endpoint derivative) and `e = exp(-(8π²νT)) < 1`. At `T = 0`, `Icc 0 0 = {0}` gives `e = 1` and `derivWithin = 0`; for `T < 0`, `Icc 0 T = ∅`.
   - `hnu : 0 < nu` excludes `ν = 0`, where `drift_reverses` (`Attack.lean`) is a non-constant reversible counterexample.
   - Minor note (not a flaw): applying `reverse_neg_viscosity` to both `h` and `hr` reduces `ν < 0` to `-ν > 0`, so the conclusion actually holds for all `ν ≠ 0` as well; keeping `0 < nu` is physically natural and strictly sound.

3. **Arbitrary independent pressures `p`, `q` and start `w₀`:**
   - `only_rest_reverses` allows any smooth 1-periodic `q` (unrelated to `p`) and any `w₀` (forced to `-v(·, T)` by `hr.initial_condition`).
   - This is sound and strictly stronger than fixing `q(x, t) = p(x, T - t)`: `energy_balance_at` (`Decay/Rest.lean`) cancels any smooth periodic pressure via `integral_box_pressure` using `div_free` and 1-periodicity, so no alternate pressure can rescue backward viscosity.
   - `reverse_neg_viscosity` checks out term-by-term: `∂_t(-v(x, T - t)) = ∂_t v(x, T - t)`, `((-v)·∇)(-v) = (v·∇)v`, `(-ν)Δ(-v) = νΔv`, and `-∇(p(x, T - t))` keeps its sign.

4. **`comes_to_rest` used twice (`Friction.lean` lines 60–88):**
   - `a := comes_to_rest hnu.le hT (nsOn h) hTT` gives `∫ ‖v T - m‖² ≤ e · E` with `m = ∫ y in box n, v y 0` and `E = ∫ ‖v 0 - m‖²`.
   - `b := comes_to_rest hnu.le hT (nsOn hr) hTT` runs on `ṽ(x, t) = -v(x, T - t)`. Its initial mean is `∫ (-v T) = -(∫ v T) = -m` by `integral_neg` and `mean_eq hT (nsOn h) hTT`; `hneg` rewrites `‖-v x s - -m‖ = ‖v x s - m‖`. Hence `b` becomes `E ≤ e · ∫ ‖v T - m‖²`.
   - Chaining `b` and `a` with `0 < e < 1` and `0 ≤ E` gives `E ≤ e² E`, forcing `E = 0` (`nlinarith`).
   - A third `comes_to_rest` call on `h` for any `t ∈ Icc 0 T` gives `0 ≤ ∫ ‖v t - m‖² ≤ exp(-8π²νt) · E = 0`, and `eq_zero_of_integral_box` concludes `v x t = m` for all `x` and all `t ∈ Icc 0 T`.

5. **Supporting `Decay/Rest.lean` and `Decay/Poincare.lean` checks:**
   - `mean_eq` subtracts `energy_balance` at `c = 0` and arbitrary `c`, yielding derivative `0` on `Icc 0 T`, then concludes via `ext_inner_left ℝ`.
   - `poincare_box` uses Parseval on `UnitAddTorus (Fin n)` with sharp constant `4π²`; `comes_to_rest` applies `le_gronwallBound_of_liminf_deriv_right_le` with `K = -(8π²ν)` and `ε = 0`. No missing factor of 2 or sign flip.

## Public Lean Prior-Art Search (2026-12-27)

Checked by sparse/blobless clone and keyword grep (`revers|backward|irrevers|time_rev|timeRev|neg_visc|negVisc|only_rest|arrow_of_time`) — **none found**:

- `Protonk/toromi` (`21497d2`, `formal/`): no time-reversal / irreversibility theorem (hits are `List.reverse`, `reversePair` Fourier index pairing, and conjugate-pair diagnostics).
- `Protonk/a-pulso` (`2b29e5a`, `APulso/`): no PDE time-reversal irreversibility theorem (`Reversal.lean`/`TurnCost.lean` are forward-time observable sign reversals; `RowSilence.lean` reflects spatial index `i ↦ -i`).
- `TauCetiProject/TauCeti` (`89598ff`, `TauCeti/Analysis/PDE/Incompressible/`): 0 hits.
- `AKINTECH-Driven/theorem-b` (`36102a6`, `TheoremB/`): no time-reversal irreversibility theorem (`GalerkinLocal.lean` is a backward ODE Grönwall lemma for `t ≤ 0`).
- `BenFrohman/periodic-ns-classical-continuation` (`af36bd2`, `PeriodicNSContinuation/`): 0 content hits (only `set_option backward.isDefEq...`).
- `lean-dojo/PDEAtlas` (`214af29`, `PDE/Fluid/`): 0 time-reversal hits.
- `openai/NavierStokesAndEuler` (`f9e8bc5`, full repo): no time-reversal irreversibility theorem (`backwardStress` in `TerminalStress.lean` is radial integration by parts; `jet_ofFn_reverse` is list reversal).

**Not searched in this pass:**
- `lefttosolve2/open-math-agents` (clone returned HTTP 429 rate-limit during this run).
- Palomar registry (not accessible / not searched).
