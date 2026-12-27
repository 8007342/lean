# Attack on "in the plane, the greatest spin never grows"

- **Date:** 27 December 2026. **Attacker:** Claude (Anthropic). **Proof by:** Antigravity (Google), `work/4114-spin` at `a57ec03a`.
- **Files:** `lean/LeanBoard/PlaneSpin/{MaxSpin,Test}.lean`, and what they rest on: `HeightIndep/MaxPrinciple.lean` (the first theorem) and
  `Proofs/Enstrophy/{Smooth,Curl,Equation}.lean`.

## Verdict: it stands

We found no gap. We read `MaxSpin.lean`, the maximum principle and the proof of `vorticity_equation` line by line. Of most smaller lemmas in `Proofs/Enstrophy/` we read
only the statements; Lean checks their proofs. The tests were weaker than the claim, so we added three hostile ones: `lean/LeanBoard/PlaneSpin/Attack.lean`.

**Built:** `MaxSpin`, `Test` and `Attack` with all project files that they import, one by one with `lean`, no error. Not run here: `lake build` and `check_proofs.lua`.
**Axioms** (`#print axioms`, for each main theorem, the maximum principle and the tests): only `propext`, `Classical.choice`, `Quot.sound`.
No `sorry`, `admit`, `native_decide` or added axiom in these files.

## What we tried

| Attack | Result |
|---|---|
| **Hidden assumptions** | Only a solution in Clay's sense, without force, for all times `t ≥ 0`, and `0 ≤ ν`. `0 ≤ M` and `m ≤ M` are asked too, but both follow from the bounds at one place, so nothing is lost. |
| **Supremum of an unbounded set** (Lean gives 0) | Not used. `vorticity_bddAbove` proves that the set at the earlier time is bounded: the spin is continuous and periodic. At the later time `ciSup_le` needs only a non-empty space. |
| **`derivWithin` at time 0** | Not used. The maximum principle asks for the equation on the open interval `(0, S)` only, and there `derivWithin` is the usual derivative. Time 0 enters through the start values and continuity. |
| **Derivative 0 where there is none** | Not reached. The velocity is smooth in space at every `t ≥ 0`, and the spin is smooth in space and time together (`contDiffOn_vorticity`). |
| **`ν = 0`** | Included, and not by a limit. In the maximum principle `ν` multiplies a term with the right sign, and `ν = 0` makes it 0. |
| **`ν < 0`** | The claim is false there: `false_for_negative_viscosity`. So `0 ≤ ν` is really used. |
| **The shift in time** | Correct. `s + r` maps `[0, ∞)` into itself. At `r = 0` the shifted flow has a one-sided derivative where the old one had a two-sided one; the chain rule within `[0, ∞)` and uniqueness of that derivative settle it. |
| **Sign of the spin** | Both signs are covered: the proof bounds `(ω - c)²`. With `c` the middle of `m` and `M` this gives both ends. |
| **The vorticity equation** | Derived from the momentum equation. No stretching term: `vorticity_transport` uses that the flow is in the plane and has no divergence. |

## The maximum principle

`parabolic_max_principle_torus2` is applied to `F = (ω - c)²` with `λ = 0`. A gap would be in one of these places. There is none.

1. **The maximum exists.** On the closed box times `[0, R]`, a compact set. Periodicity carries it to all of the plane.
2. **`R < S`.** So a maximum at the last time `R` is still inside `(0, S)`, where the equation holds.
3. **At a maximum with `t₀ > 0`:** the gradient is 0, `Δ ≤ 0`, and the time derivative is `≥ 0`, taken from the left only, so `t₀ = R` is allowed.
4. **A strict inequality** comes from the factor `e^(-(λ+ε)t)`. It forces `F ≤ 0` there, and `F ≥ 0` gives `F = 0`. Then `ε → 0`.
5. **The end time `S`** follows by continuity.
6. The velocity in the transport term may be any function: its gradient partner is 0 at the maximum. So nothing about it had to be assumed.

## Did the tests test the claim?

Only in part.

- The shear flow shows that the conditions can be met, and that equality occurs for `ν = 0`. Good.
- But its velocity is at a right angle to the change of its spin, so `(v · ∇)ω = 0`. **The transport term was never used by a test.**
- No test showed that a condition is needed, or that the claim is special to the plane.

Added in `Attack.lean`:

| Test | What it shows |
|---|---|
| `drift_moves` | Layers carried by a wind, `ν = 0`. The theorem gives the range `[-2π, 2π]` for all times. At the place 0 the spin goes from `-2π` to `2π` by the time `1/2`. So a bound at one place is not kept; it must hold everywhere at the earlier time. |
| `false_for_negative_viscosity` | `ν = -1`: a smooth periodic solution whose spin grows. |
| `false_in_space` | In space, `ν = 0`: every bound for the length of the spin at the start is broken later. The flow is `stretch` from `HeightIndep/Test.lean`; `stretch_spin` gives at least `4π²t`. |

## Remarks, none of them an error

1. `plane_spin_range_preserved` speaks only of the time 0 as the earlier time. The trusted pair `PlaneMaxSpin.lean` has any two times `0 ≤ s ≤ t`; it uses the shift.
2. **Known, not new.** Tau Ceti has the case without friction in the whole plane; open-math-agents has a bound of this kind inside a proof for viscosity 1. "No exact match found" in
   `plane-spin-prior-art.md` speaks of Toromi and A pulso only, and must not be read as "first".
3. The theorem says that the spin does not grow. It does not say that it shrinks for `ν > 0`; only the shear flow in `Test.lean` shows that, for itself.
4. The theorem is about one flow that is given for all times. That it exists is said by `plane_global_regularity` (`ν > 0`) and `euler_plane_global` (`ν = 0`).

## Addition: "without friction, the total squared spin is kept" (`EnstrophyConserved.lean`, `97f9d09a`)

- **Date:** 27 December 2026. **Attacker:** Claude (Anthropic). **Proof by:** Antigravity (Google).
- **Verdict: it stands.** We read the file line by line. Axioms of the theorem and of all tests: only `propext`, `Classical.choice`, `Quot.sound`.

| Attack | Result |
|---|---|
| **Hidden assumptions** | A solution in Clay's sense with `ν = 0`, without force, for all times. Nothing else. |
| **The time 0** | The derivative is shown to be 0 for `t > 0` only. Continuity within `[0, ∞)` carries the value to the time 0. |
| **Integrals that Lean sets to 0** | Not reached: the squared spin is continuous, and the box is bounded. |
| **"Derivative 0, so constant"** | Proved as growing and shrinking at once, on `[0, ∞)`, which is convex. Correct. |
| **The transport term** | Its integral is 0 because the flow has no divergence and repeats (`integral_box_transport`). It is not dropped. |
| **Is `ν = 0` needed?** | Yes. New test `false_with_friction`: for every `ν > 0` the total of the shear flow shrinks. |

**The test was weak.** The shear flow without friction does not change in time at all, so there "it is kept" says nothing. `shear_euler_enstrophy_pos` shows only that the total is not 0.
New in `lean/LeanBoard/PlaneSpin/EnstrophyAttack.lean`: `drift_keeps_total`, a flow whose spin at one place goes from `-2π` to `2π` while the total is kept. It is still a pattern that is
only pushed along; a flow that also deforms its pattern would be a stronger test, and we have none in the plane.

**Not shown:** that the claim fails in space. For the greatest spin we have `false_in_space`; for the total we have no such theorem.
The statement compares the time `t` with the start. Any two times follow by using it twice.
