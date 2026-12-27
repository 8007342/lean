# Plan: an approximate flow as a certificate

**All of it is proved, 27 December 2026** (theorem C, C1, C2, C3, the test and the example with numbers; section 5).

**Known, not new.** *Toromi* by Adam Hyland (10 December 2026, https://github.com/Protonk/toromi) already has a certificate and its converse in Lean, for viscosity 1 and mean velocity 0,
in another norm. Ours covers every viscosity, every mean velocity and Clay's definitions. We do not repeat the converse. The search: `research/lean/certificate-prior-art.md` (branch `work/4126-cert`).

- **Date:** 27 December 2026, by an AI agent (Claude). **Branch:** `work/4127-cprf`. **Lean:** `lean/LeanBoard/Certificate/`.
- The idea is old: a posteriori regularity (Chernyshenko, Constantin, Robinson
  and Titi 2007; Dashti and Robinson 2008; Morosi and Pizzocchero from 2011 on). No "first" claims.
- **This does not settle the prize problem.** A certificate speaks about one start and the starts near it.

## 1. Statement

Everything repeats with period 1, `n = 3`, no outside force, `ν > 0`, `T > 0`, all integrals over the unit box.

- `u₀` is an allowed start. `w` is a smooth divergence-free field on `[0, T]` and `q` a smooth function: the approximate flow.
- The residual is `r = ∂ₜw + (w·∇)w - νΔw + ∇q`.
- `Y(t) = ∫‖v - w‖² + ∑ᵢ ∫‖∂ᵢ(v - w)‖²` is the distance to the true flow `v`. It is the full H¹ distance, with the mean.
- Known numbers for each time: `‖∇w‖ ≤ G(t)` and `‖∇²w‖ ≤ H(t)` at every point (operator norms), and `∫‖r‖² ≤ R(t)`.

**Theorem C (barrier form).** Let `B` be a function on `[0, T]` with

    Y(0) < B(0),   B' > (4G + 2H + ν) B + 3R/ν,   B ≤ 16 ν².

Then the smooth solution from `u₀` exists on all of `[0, T]`, and `Y(t) ≤ B(t)` there.

**Corollary C1 (constant bounds).** `exp((4G + 2H + ν) T) · (Y(0) + 3RT/ν) < 16 ν²` is enough.

**Corollary C2 (for ever).** If also `T > E/(2ν³)`, or `T > (1 + log max(1, 4π²E'/ν²))/(8π²ν)`, the solution goes on for ever (`trouble_only_early`,
`trouble_only_early_log`). `E` and `E'` belong to `u₀`, not to `w`.

**Corollary C3 (a ball).** If `v*` is a smooth solution on `[0, T]`, some `ε > 0` serves for all starts with `Y(0) < ε`.

## 2. Proof

Let `v` solve on `[0, S]`, `S ≤ T`; `e = v - w`, `π = p - q`. Then `div e = 0` and

    ∂ₜe = νΔe - ∇π - (w·∇)e - (e·∇)w - (e·∇)e - r.

Write `X = ∫‖e‖²`, `S = ∑ᵢ∫‖∂ᵢe‖²`, `D = ∫‖Δe‖²`, `Y = X + S`.

1. **Energy.** Transport and pressure do no work, friction has the right sign:
   `X' ≤ 2G X + 2√(R X) ≤ (2G + ν) X + R/ν`.
2. **Steepness.** One integration by parts (Green) gives `½S' = -∫⟨∂ₜe, Δe⟩`. The pressure drops out, since `div Δe = 0`. The rest:
   - `-νD` from friction.
   - `∫⟨(a·∇)e, Δe⟩ = -∑ₖ∫⟨(∂ₖa·∇)e, ∂ₖe⟩` for every divergence-free `a`. For `a = w` this is at most `G S`; the size of `w` itself does not enter.
     **For constant `a` it is 0.** That settles the mean velocity: no Galilean shift is needed.
   - `∫⟨(e·∇)w, Δe⟩ ≤ G S + H √3 √(X S) ≤ G S + H Y`. Here the mean of `e` does enter, and `X` contains it.
   - `∫⟨(e·∇)e, Δe⟩`: take away a constant `c` (previous point). Then `‖e(x) - c‖² ≤ 52/(2π)⁴ · D` at every point, by Fourier series, Cauchy–Schwarz and our own
     `∑_{k≠0} |k|⁻⁴ ≤ 52` (`SlowModes.lean`). Since `52/(2π)⁴ < 9/256`, the term is at most `(3/16) √S · D ≤ ¾ νD` **as long as `S ≤ 16ν²`**.
   - `∫⟨r, Δe⟩ ≤ ¼νD + R/ν`.
   So `S' ≤ 4G S + 2H Y + 2R/ν` below the threshold. All of `D` is used up.
3. **Sum:** `Y' ≤ (4G + 2H + ν) Y + 3R/ν` while `S ≤ 16ν²`.
4. **Barrier.** Where `Y = B`, `S ≤ Y = B < 16ν²`, so 3 holds and `Y' < B'`. A curve that starts below and is slower at every meeting stays below
   (Mathlib, `image_le_of_liminf_slope_right_lt_deriv_boundary'`). No separate argument for "as long as".
5. **Existence.** On every `[0, S]` the energy of `v` is at most that of `u₀`, and `∑∫‖∂ᵢv‖² ≤ 32ν² + 2 max ∑∫‖∂ᵢw‖²`, independent of `S`. So one restart time
   serves for all restarts (`ns3d_local_regularity_uniform`, `glue_restart`), and finitely many steps reach `T`.

Not needed: Ladyzhenskaya, Sobolev six, the criterion of Beale, Kato and Majda. The theorem on slow flows is not used in the proof, only its lattice sum.

**Gap found: none.** `ν > 0` is used in the threshold, for `r`, and for the restart time.

## 3. Is it empty?

- **Slow flows are inside.** `w = 0`, `r = 0`: a start with `exp(νT) Y(0) < 16ν²` passes. (The threshold is four times that of `ns3d_slow_global` in `√S`, but here the mean counts.
  Take `w` = the constant mean and it does not.)
- **Beyond them.** `w = v*` an exact solution on `[0, T]`, `r = 0`. `G` and `H` are finite because `w` is smooth on a compact set. So `ε = 16ν² exp(-(4G + 2H + ν)T)` gives a full ball of starts
  in H¹, nearly all without a formula. With `v*` the sliding layers of `EarlyTest.lean`, too steep for the slow theorem, and `T` beyond the early time, all of them go on for ever.
- **What could make it empty.** (a) A forgotten condition that no `w` meets: excluded by the test. (b) `B < 16ν²` together with `B' > aB` over a long `T`: always possible for small `Y(0)` and `R`, since the
  problem for `B` is linear. (c) Two notions of the residual (one-sided time derivatives at 0 and `T`): it is defined with `derivWithin` on `[0, T]`, as in our solutions.

**How small must `r` be?** Honestly: very small, soon. Take layers of amplitude `A`, `a = A/ν`, and `T` the logarithmic time. The slow theorem stops at `a ≈ 0.23`.

| `a` | exponent with constant `G`, `H` | room for `Y(0)/ν²` | exponent with fading `G(t)`, `H(t)` | room for `Y(0)/ν²` |
|---|---|---|---|---|
| 1 | 5.3 | 0.08 | 2.3 | 1.6 |
| 3 | 25 | 4 · 10⁻¹⁰ | 7.6 | 8 · 10⁻³ |
| 10 | 113 | 10⁻⁴⁸ | 26 | 7 · 10⁻¹¹ |

(By hand: `G ≈ 2πA`, `H ≈ 4π²A`, fading like `exp(-4π²νt)`.) The total `(3/ν)∫R` must fit into the same room. So the barrier form with `G(t)` matters, and Corollary C1 is
for small examples. A spectral method reaches 10⁻¹¹; turbulent flows are out of reach, since the exponent grows with the steepness of the flow.
Possible gains, not needed now: use a part of `D ≥ 4π²S` as damping (a smaller threshold pays for it); treat the mean apart.

## 4. Two examples with numbers

Waves `(sin 2πx₁, sin 2πx₂, sin 2πx₀)` with a strength `a`, viscosity 1, in `Example.lean`.

**These starts were in reach before, on paper.** Toromi's `global_of_strict_entry` asks `∑ |û(k)|/|k| < 2` (viscosity 1, period 2π). In those units the start is
`(a/2π)(sin y₁, sin y₂, sin y₀)`: six waves with `|k| = 1` and `|û(k)| = a/4π`, sum `3a/2π`. That is 0.48 for `a = 1`, 0.14 for `a = 3/10`, and below 2 up to `a = 4π/3 ≈ 4.2`.
(By `negative_h1_lattice` he allows about `371 ν²` for the sum of the squares of all nine slopes, with period 1; here that sum is `6π²a²`. The slow theorem
measures by the operator norm, whose square is at least a third of the sum. In that measure he allows at least about `123 ν²`, and we allow `ν²`.) So the examples show how a certificate works, not a flow that nobody could settle.

**Strength 3/10, from the trusted theorem** (`gentle_global`, by `ClayNavierStokes.space_certificate`):

| `G` | `H` | `R` | `T` | `E/2` | left side of `h` | allowed | `∫‖∇u₀‖²` |
|---|---|---|---|---|---|---|---|
| 19/10 | 12 | 1/3 | 7/100 | 27/400 | `(7/100) e^2.282 ≈ 0.69`, in Lean `< 1` | 16 | in Lean `> 1.7`; the slow theorem allows 1 |

**Strength 1, from the finer form** `certificate_global_log` (`waves_global`):

Start `u₀ = (sin 2πx₁, sin 2πx₂, sin 2πx₀)`, `w = e^(-4π²t) u₀`, `q = 0`, `T = 1/10`. With `g = e^(-4π²t)`: `G = 2πg`, `H = 4π²g`, `R = 4π²g⁴`, and

    B = e^((2/π + 2)(1 - g) + 2t) (1/25 + (3/4)(1 - g⁴)),   largest value about 12.8, allowed 16.

- `w` is not an exact flow, for any pressure (`not_exact`).
- `∫‖∇u₀‖² > 19`, where `ns3d_slow_global` allows 1 (`waves_steep`).
- The start changes along every line (`waves_change`), so the theorems on flows that are the same at every height do not give it.
- **Room.** Little: with this `w` and bounds of this form, waves a tenth stronger do not pass. The constant form (`certificate_global`) does not reach strength 1: its exponent would be `(8π + 8π² + 1) · 3/4`, about 79. By hand, it reaches strength 0.35; it is used above for 3/10.

## 5. Lemmas, hardest first: all proved

Files in `lean/LeanBoard/Certificate/`. The definitions `IsApprox`, `residual` and `size` are in `lean/LeanBoard/Defs/ApproximateFlow.lean`;
the trusted pair is `lean/LeanBoard/{Statements,Proofs}/SpaceCertificate.lean` (from `certificate_global`).

| ID | Lean name | File | Content |
|---|---|---|---|
| **S1** | `osc_sq_le` | `Sup.lean` | `∃ c, ∀ x, ‖e x - c‖² ≤ 52/(2π)⁴ ∫‖Δe‖²` |
| **S2** | `green`, `integral_adv_laplacian` | `Space.lean` | Green, and the identity for `∫⟨(a·∇)e, Δe⟩` |
| **S3** | `steepness_rate` | `Space.lean` | step 2 at one time |
| **S4** | `energy_rate`, `total_rate` | `Space.lean` | steps 1 and 3 at one time |
| **T1** | `size_hasDerivWithinAt` | `Time.lean` | `Y' = 2∫⟨∂ₜe, e⟩ - 2∫⟨∂ₜe, Δe⟩` for `0 < t < S` |
| **T2** | `dist_le_barrier` | `Time.lean` | step 4. The rate is needed only for `t > 0`: since `Y(0) < B(0)`, the curve may start a little later |
| **T3** | `extend_to` | `Theorem.lean` | one bound for all `[0, S]` gives a solution on `[0, T]` |
| **C**, **C1**, **C2** | `certificate`, `certificate_const`, `certificate_global`, `certificate_global_log` | `Theorem.lean` | section 1 |
| **C3** | `ball`, `global_open` | `Ball.lean` | the starts whose flow is smooth for ever form an open set in H¹ |
| Test | `stirred_global` | `Test.lean` | starts too steep for `ns3d_slow_global` that change along each axis, by the certificate |
| Examples | `gentle_global`, `waves_global` | `Example.lean` | section 4 |

**What the test does not show.** Its approximate flow is an exact one (`r = 0`), and the size of `δ` is not computed. The examples of section 4 have both, `r ≠ 0` and numbers.
