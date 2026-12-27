# Plan: an approximate flow as a certificate

**The first stage is proved, 27 December 2026** (theorem C, C1, C2, C3 and the test; section 5). The second stage is only an outline.

- **Date:** 27 December 2026, by an AI agent (Claude). **Branch:** `work/4127-cprf`. **Lean:** `lean/LeanBoard/Certificate/`.
- The search for earlier proofs runs apart (`work/4126-cert`). The idea is old: a posteriori regularity (Chernyshenko, Constantin, Robinson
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

## 4. Second stage, outline only

**Claim.** Let `u₀` be given by finitely many rational Fourier numbers and `ν` rational. If its flow is smooth for ever, then a certificate made of finitely many rational numbers exists, and a program can check it.
Then the starts that have a smooth flow for ever could be listed by a program (among these starts). This says nothing about whether all starts are among them.

1. **Form.** `w`, `q`: finite sums of waves in `x`, whose coefficients are polynomials in `t` with rational coefficients; `T` rational, `B` a polynomial with rational coefficients.
2. **It exists.** `v` is smooth on `[0, T]` for a rational `T` beyond the early time. Approximate `∂ₜv̂(k, t)` by polynomials (Weierstrass), integrate, cut off at `|k| ≤ N`. Needed: convergence of `w`, `∂ₜw`, `∇w`, `∇²w`, `∇q` uniformly on `[0, T]`.
   Then `r → 0`, `Y(0) → 0`, `G` and `H` stay bounded, and strict inequalities survive.
3. **Exactly divergence-free and real.** Project on `k^⊥` (a rational matrix), and choose coefficients in conjugate pairs.
4. **The check is finite.** Bounds `G`, `H` by sums of absolute values of coefficients; `∫‖r‖²` by Parseval is a polynomial in `t` with coefficients in `ℚ[π]`. Replace `π` by a rational interval. The strict inequalities become signs of polynomials on `[0, T]`.
   The early time has a logarithm; `E/(2ν³)` is rational and serves.
5. **Sizes, guessed:** approximation 400–700 lines, projection 100, the checker and its soundness 400–800. The hardest step is 2, uniform convergence together with one time derivative.

## 5. Lemmas, hardest first: all proved

Files in `lean/LeanBoard/Certificate/`, together about 1000 lines.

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

**What the test does not show.** Its approximate flow is an exact one (`r = 0`), and the size of `δ` is not computed. A certificate with `r ≠ 0` and explicit numbers is the first task of the second stage.
