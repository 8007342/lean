# Attack on the theorem about flows that are the same at every height

27 December 2026, by Claude (reader; the proof of `D1` to `D5` is by Antigravity). Read at `f1b76b2f` of `work/4101-hght`:
`lean/LeanBoard/HeightIndep/`, and the pair `NS3DSameHeight.lean` in `Statements/` and `Proofs/`, which I wrote myself, so
that pair needs another reader.

**Result: no fatal flaw found, and nothing vacuous found.** The end theorems use only the three standard axioms.

"Lean" below means proved in `HeightIndep/Test.lean`; "read" means I compared the text by eye.

## Are the definitions what they claim?

| Definition | Result | How |
|---|---|---|
| `IsHeightIndep` | A field has it exactly if it is a function of coordinates 0 and 1. For smooth fields: exactly if the derivative in direction 2 is 0. The height `x 2` itself does not have it. | Lean: `heightIndep_iff`, `heightIndep_iff_D` |
| `h : ℝ` in it | This matters. For `h = 1` every periodic flow would pass; `sin 2πz` is periodic and is not height-independent. | Lean |
| `horizVel`, `vertVel` | Together they give back a height-independent flow. For any other flow they are only the slice at height 0; all theorems about solutions assume the condition at time 0. | Lean: `parts`; read |
| `horizPres` | The slice of the pressure at height 0. By `pressure_height_indep` nothing is lost for these solutions. | read |

## Can the conditions be met?

Two exact flows, both with pressure 0, not at rest, rising and falling:

- `drift`: `e₁ + e^(-4π²νt) (sin 2π(y - t), 0, cos 2π(y - t))`, for every real `ν`. It changes in time at `ν = 0` too.
- `stretch`: `(sin 2πy, 0, sin 2π(x - t sin 2πy))`, for `ν = 0`. It changes, and its vertical slope grows.

`velocity_height_indep`, `horizVel_nsOn` and `vertVel_pde` are applied to both. `pressure_height_indep` and
`parabolic_max_principle_torus2` are applied to `drift`, `horizVel_uniform_bounds` with `vertical_grad_bound` to `stretch`.
The final theorem is applied to `drift`: by uniqueness its velocity is `drift` (`global_is_drift`, for `ν ≥ 0`).

- **`S`.** All theorems demand `0 < S`. For `S ≤ 0` they claim nothing. The solutions above exist on every `[0, S]`.
- **`ν = 0`.** Not empty: `stretch` uses it, and `vertVel_pde` is then pure transport.
- **`M` and `B`.** A negative `M` in `vertical_grad_bound` cannot be met, which is harmless. The bounds come from
  `horizVel_uniform_bounds`, which gives `0 ≤ M_U`.

## Is the bound of the spin honest?

It must depend on `T`: the spin of `stretch` at the origin is at least `4π²t` (`stretch_spin`), and the flow is smooth for all
times. `spin_uniform_bound` chooses `W` after `T`, and before `S`, `v` and `p`. This is the right order (read).

**The plan had a gap here, the proof does not.** Section 6, step 4 of the plan says that `BKM.third_bounded` gives one bound
`B(T)` for all `S ≤ T`. Its statement does not: `∃ B` comes after `v`, so `B` could differ from solution to solution, and the
restarts could get shorter and shorter. `third_uniform_bound` in `SpinBound.lean` proves the uniform bound anew, with `B`
before `S` and `v`. The text of the plan should name that theorem.

## Does the final statement say what the sentence says?

"A flow that is the same at every height never breaks down, even when the water moves up and down."

- `ns3d_height_independent_global` asks for the same height only at the start and says nothing about later times. The pair
  adds it for all `t ≥ 0`; `velocity_height_indep` gives it.
- There is no bound on the size of the start, and the force is 0. The condition is written out, without `IsHeightIndep`.
- The vertical velocity is not forced to be 0: the start of `drift` meets all conditions (`drift_ok`).
- Not said: that the solution is unique, that the pressure is the same at every height, and any bound for large times.
- It is a special case and not the prize problem. The docstring says so.

## Not checked

- The insides of the proofs of `MaxPrinciple.lean` beyond the statements: there I rely on Lean's kernel.
- Who proved this first on paper. The plan named two papers of 1968; the coordinator doubts that they treat these flows, so
  the names are out until the source is checked. Earlier formal proofs: I did not search; see `height-prior-art.md`.
- `check_proofs.lua`, the journal and the site. Nothing is locked.
