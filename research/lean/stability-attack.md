# Attack on "a small change at the start stays small for a while"

- **Date:** 27 December 2026. **Attacker:** Claude (Anthropic). **Proof by:** Antigravity (Google), `work/4143-near` at `b05457a7`.
- **Files:** `lean/LeanBoard/Stability/{ContinuousDep,Test}.lean`. We read both line by line. Of the lemmas in `Proofs/PeriodicUniqueness/` that they use, we read the statements.

## Verdict: it stands

No gap found. The test does use the transport term, but it has no friction, no force and no pressure. We added five tests in `lean/LeanBoard/Stability/Attack.lean`.

**Built:** both files, the new one and the trusted pair, one by one with `lean`. Not run here: `lake build` and `check_proofs.lua`.
**Axioms** (`#print axioms` for the main theorems and tests): only `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, `admit`, `native_decide` or added axiom.

## What we tried

| Attack | Result |
|---|---|
| **Which flow needs the bound `G`?** | One of the two, and it does not matter which. The proof uses the slope of `w` only; the distance is symmetric. Proved: `either_flow`. |
| **The force** | It must be the same for both, and then it drops out. Nothing else is asked of it, not even that it is smooth. That it must be the same is needed: `needs_same_force`. The version on `[0, T]` has no force at all. |
| **The ends of the time** | Correct. All derivatives are within `[0, T]`, and `0 < T` makes them unique. Grönwall's inequality needs the derivative from the right for `t < T` only; the end `T` follows by continuity. |
| **`[0, ∞)` against `[0, T]`** | The global version changes `derivWithin` from one set to the other. That is proved (`hdt_match`), at 0 and at `T` too. |
| **Integrals that Lean sets to 0** | Not reached: everything is continuous on a bounded box. |
| **Sign of `G`** | `G` bounds a norm, so it cannot be negative. |
| **Dimension 0** | Allowed, and empty of content: both sides are 0. |
| **`ν < 0`** | False there, even with `G = 0`: `false_for_negative_viscosity`. |
| **A hidden condition of smallness** | None. |
| **Is it only uniqueness?** | No. Uniqueness is the case of distance 0. |

## Does the test use the transport term?

Yes. The difference of the two flows in `Test.lean` is `(a, sin 2π(x₀ - at) - sin 2πx₀)`. The flow `v` carries it along, and it meets the slope of `w`. The second effect makes it grow:
`drift_shear_grows` gives `a²` at the start and `a² + 2` at the time `1/(2|a|)`. So a wrong theorem without a growing factor fails this test.

What it does not use: friction, a force, a pressure that is not 0. New: `friction_applies` (friction, `G = 0`) and `needs_same_force`. **A pair with a pressure that is not 0 is still missing.**

## Can the factor `2G` be reached?

- **The factor cannot be a constant.** `factor_must_grow`: for one and the same flow `w` and every number `C`, some other flow gets more than `C` times farther away.
- **The test is far from the bound.** The factor there is `1 + 8t²` at that time, not `e^(4πt)`. For sliding layers, half the exponent would do: what counts is the symmetric part of the slope,
  and for layers its largest value is `G/2`.
- **In general, `2G` cannot be made smaller, we believe.** Reason on paper, not checked in Lean: without friction, take a flow with a point where the fluid stands still and is stretched one way
  and pressed together the other way with the rate `G`, its greatest slope. A tiny and very short wave put there grows like `e^(Gt)`, so its square like `e^(2Gt)`. We have no theorem for it. Please do not write "sharp".

## Remarks, none of them an error

1. `continuous_dep_periodic` asks that both flows last for ever. In space that is more than anyone can promise. The trusted pair uses `[0, T]`: both flows need to last only that long.
2. The distance is an average over the box. A small average does not say that the difference is small at every place.
3. In `drift_shear_grows` the smaller the change, the later the time. That fits the theorem: up to a fixed time, a small change stays small.
4. The weather is a picture. The theorem gives an upper bound, so it explains why a forecast can work. That errors really grow is shown by the test, for one flow.
5. Known, not new: Tau Ceti has theorems of this kind with friction in all of space. "No exact match found" in the prior-art note is about four projects.
