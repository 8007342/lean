# Attack on "a mirror symmetry stays" and "friction forbids every rhythm"

- **Date:** 27 December 2026. **Attacker:** Claude (Anthropic). **Proofs by:** Antigravity (Google), `work/4158-mirr` at `97395bec`.
- **Files:** `lean/LeanBoard/Mirror/{Symmetry,Test}.lean` and `lean/LeanBoard/Decay/NoRhythm.lean`. We read `Symmetry.lean` and `NoRhythm.lean` line by line. Of `Test.lean` we read the flows and the statements; Lean checked the rest.

## Verdict: both stand

No gap found. The three test flows of the mirror theorem are weak: they keep their pattern and only fade. We added a flow whose pattern changes, and tests for each condition, in `lean/LeanBoard/Mirror/Attack.lean`.

**Built:** all these files and the trusted pair, one by one with `lean`. Not run here: `lake build` and `check_proofs.lua`.
**Axioms** (`#print axioms` for the theorems and tests): only `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, `admit`, `native_decide` or added axiom.

## Row P: the mirror

| Attack | Result |
|---|---|
| **Is `mirror` what a reader expects?** | Yes, for points and for velocities: coordinate `k` changes its sign. It leaves exactly the points with `x_k = 0` in place (`mirror_fixes`). On a line it is `x ↦ -x` (`mirror_dim_one`). |
| **`v` against `u₀`** | The condition speaks of the start `u₀` only. The result speaks of `v` at every time in `[0, T]`, with 0 and `T`. |
| **Uniqueness with another pressure** | Correct. The mirrored flow comes with the mirrored pressure. `NSOn.unique` allows two different pressures and compares the velocities only. |
| **The wall `x_k = 1/2`** | Correct. The mirror sends `1/2` to `-1/2`, one period away. By the period all planes with `x_k` a whole or a half number are walls. The theorem names two. |
| **Other planes** | Not walls: `moving_cells` has flow across `x₀ = 1/4`. |
| **No symmetry at the start** | Then the claim is false: `crossVel_breaks_symmetry`, by Antigravity. |
| **A force** | Then it is false: `needs_no_force`. A force that is itself symmetric should do no harm; that is not proved. |
| **No period** | Then it is false. It is enough that the pressure does not repeat: `needs_periodic_pressure`, with a velocity that does. |
| **`ν ≥ 0`** | Used for uniqueness. We have no counterexample for `ν < 0`, and we expect none. For real fluids nothing is lost. |
| **`0 < T`** | For `T = 0` only the start is left, so nothing is lost. |
| **Dimension 0 and 1** | Dimension 0 has no direction `k`, so the theorem is empty. In dimension 1 a flow that keeps its volume is the same everywhere, so a symmetric one is at rest. |

### The weak place in the tests

In `Test.lean` each flow is a fixed pattern times a number that falls. If the start is symmetric, every later time is so at once, without the theorem. With `ν = 0` these flows do not change at all.

**New: `moving_cells`.** The whirls are carried along the wall by a wind of speed 1, for every `ν ≥ 0`, with a pressure that is not 0. At the place `(1/4, 0)` without friction, the speed across is 1 at the time 0 and 0 at the time 1/4.
The theorem applies and gives the walls. It rests on `with_wind`: a steady wind may be added to a flow on `[0, T]`. One limit is left: seen from the moving wind, this flow too only fades. An exact flow with a richer change is not in our tests.

### "A wall that lets the fluid slide along it"

The theorem says `v_k = 0` on the wall. That alone does not say that the wall does not brake. **New: `wall_lets_slide`:** on both walls the speed along the wall has no slope across the wall. So the words are right. That the fluid really moves along the wall is in `oneWay_only_one_direction`.

What is not shown: that no drop crosses. That needs the paths of the drops.

## Row Q: no rhythm with friction

`v(T) = v(0)` at every place, with `ν > 0`, no force, and a flow that repeats in space, gives one constant wind on all of `[0, T]`. The proof is right: the stirring at `T` is at most `e` times the stirring at the start, with `e < 1`; both are equal, so it is 0, and then it is 0 at all times.

| Attack | Result |
|---|---|
| **No friction** | False: `rhythm_without_friction`. The drifting corkscrew comes back at the time 1. |
| **A force** | False: `rhythm_with_force`. A swinging force makes the fluid swing. Tides are such a rhythm. |
| **A pressure that does not repeat in space** | False: `rhythm_without_periodic_pressure`. |
| **Does the pressure have to come back?** | No, and the theorem does not ask for it. |
| **The way it is told** | It is about coming back exactly, everywhere at once. "Almost the same again" is not covered. |

For the remark on ns-friction-arrow: "Without an outside force, a stirred fluid with friction never comes back to an earlier state." Any two times `s < t` may take the place of 0 and `T`, by a shift of the time. The theorem as written has 0 and `T`.

## Known before

`research/lean/mirror-prior-art.md`: `mirror_invariant` in `chubbybrookloachh/navier-stokes-lean` (24 November 2026) has the symmetry for dimension 3, `ν > 0`, `x₃ = 0`, by the same plan. The trusted pair names it. We did not look at that project again.
