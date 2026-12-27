# A mirror symmetry stays, and friction forbids a rhythm: who had it before us

> **Added on 27 December 2026.** We also searched atlas-lean and formal-papers, by content. formal-papers has a mirror symmetry that stays, for a channel in the plane with walls that let the fluid slip.
> Commits, words and nearest finds: `research/lean/atlas-paperlib-check.md`.

- **Date:** 27 December 2026. **By:** a subagent of Claude, before any page was written.
- **Searched for:** rows P and Q of `research/lean/flow-candidates.md` (branch `work/4157-next`, `4a8c05ce`).
- **Row P in Lean: found, for space with friction and one mirror.** The search by Antigravity in six projects found none. This find corrects it.
- **Row Q in Lean:** found only for flows that do not change at all. None found for a flow that comes back after a time `T`.
- **In mathematics both are known.** Nothing here was built by us: we read the text of the files.

## Row P in Lean: the mirror

**The find.** `chubbybrookloachh/navier-stokes-lean`, file `NavierStokesBlowup.lean`, public since 24 November 2026 (`ae94a64`; we read `5aa139a`).

| Line | Name | What it says |
|---|---|---|
| 736 | `MirrorSymmetric` | `v (refl x) = refl (v x)` for all `x`, where `refl` turns `x₃` into `-x₃` |
| 854 | `reflectSol` | the mirror picture of a solution is a solution |
| 1054 | `nsUnique` | two solutions with the same start and the same friction are equal |
| 1139 | `mirror_invariant` | **if the start is mirror-symmetric, the flow is so at every time in `[0, T)`** |
| 1855 | `toroidalDipoleInit_mirror` | a start that is smooth, not zero, and mirror-symmetric |

The proof is the plan of row P: reflect, then use uniqueness. The files say that they have no `sorry` and no axiom, and our search for both words found them only in comments.

| | `mirror_invariant` | Row P |
|---|---|---|
| Dimension | 3 | every dimension |
| Friction | `ν > 0` | `ν ≥ 0`, so also without friction |
| Mirror | `x₃ = 0` only | every direction `x_k = 0` |
| Smoothness | three derivatives inside, less at the time 0 | the Clay definitions, all derivatives |
| Times | `0 ≤ t < T` | `0 ≤ t ≤ T` |
| Walls, `v_k = 0` on `x_k = 0` and `x_k = 1/2` | no theorem found; a comment at line 1478 names the second mirror at `x₃ = 1/2` | part of the theorem |

So the core of row P is there. The walls are a short step from it. What we did not find is the case without friction, the other dimensions, and the walls as a theorem.

**Other finds near it.**

| Where | What it is | Why it is not row P |
|---|---|---|
| PDEAtlas (`214af29`, 23 December 2026), `PDE/Fluid/Boussinesq/HalfPlane/Symmetry.lean`: `IsSolutionOn.reflected` (204), `IsSolutionOn.isReflectionSymmetric` (371) | **a mirror symmetry stays**, also by reflection and uniqueness | another equation: Boussinesq, with a temperature, in a half plane |
| open-math-agents, `reductions/wp-regularity-of-solutions-of-euler-equations.R1.H2.R1.lean`: `initial_rotate` (296), `solution_rotate_back` (354) | a turned or mirrored solution of Euler's equations is a solution, for **every** linear isometry of space | whole space, no friction; no theorem that a symmetry stays |
| Tau Ceti (`017645e1e7`), `IsSolution.galilean` in `Analysis/PDE/CompressibleEuler/Galilean.lean` | the same for a gas, with turning, mirror and a steady wind | compressible Euler; no theorem that a symmetry stays |
| OpenAI (`f9e8bc5`), `FiniteFamily.solution_odd` in `Euler/CorrectionAssemblyParity.lean`, and the same in BlowupZoo | oddness `v(-x) = -v(x)` by uniqueness | for the correction terms of one construction, and through a point, not a plane |
| Toromi (`21497d2`), `Cyclic.lean`, `rhs_rotate` | changing the coordinates in a circle | for a finite sum of waves only |
| PDEAtlas, `PDE/Fluid/DeGregorio/Reflection.lean` and `Translation.lean` | mirror and shift of a solution | a model on a line |

**Shifts and turns that stay.** None found for the equations of a fluid. Our own `ns3d_same_height_global` has one case: a start that is the same at every height stays so.

## Row Q in Lean: the rhythm

Row Q: `ν > 0`, no outside force, and `v(T) = v(0)` give a constant wind.

| Where | What it is | Why it is not row Q |
|---|---|---|
| `chubbybrookloachh/navier-stokes-lean`, `NavierStokesObstructions.lean`, `NSSteadyState.exists_const` (127) | **every flow that does not change in time is a constant wind**: periodic, in space, `ν > 0`, no force | only the steady flow, which is a special case of row Q |
| `awkronos/navier`, `CompactSupportSteadyObstruction.lean`, `steady_compactSupportClassicalSolution_eq_zero` (88) | a steady flow with friction that is zero far away is zero | whole space, steady |
| `awkronos/navier`, `docs/NS_REMAINING_CLASSES_1213.md`, `lattice_steady_ns_trivial` | the document says that the steady case on the torus is formalized for sums of waves | **we found the name only in the documents**, in no Lean file |

For us row Q is a corollary of `comes_to_rest`. The stirring at the time `T` is at most `exp (-8 π² ν T)` times the stirring at the start. If both are equal, the stirring is zero.
**Our advice:** a remark or a small second theorem beside `friction_arrow`, not a page.

## Where we searched

- **The projects of the earlier search,** in the text of all Lean files. They include Mathlib, Tau Ceti, OpenAI, BlowupZoo, PDEAtlas, five projects of Frohman, `awkronos/navier`, Buckmaster's `navier-stokes`, Toromi and A pulso.
- **Words:** mirror, reflect, parity, odd, even, symmetric, rotate, isometry, Galilean, translate, equivariant, slip, impermeable, symmetry plane; steady, time-periodic, `v T = v 0`.
- **open-math-agents:** 53 files on Navier–Stokes and Euler at `1d748ef`, and the one new file at `60117a2c` (27 December 2026). GitHub cuts the list of the folder `proofs` at 100,000 names, at the letter o. So a file whose name starts later may be missing.
- **`ChironTheCentaur/formal-conjectures-proofs`** (`3ebbe22`): the full list of 578 names has no file on these equations.
- **24 more projects** from the search of GitHub on this day, by the names of their theorems only, in a quick look. They include the projects of `david44hello`, `DavidFox998/navier-stokes` and `edcrfv/Fluid-PDEs-in-Lean-Foundation`. None found.
- **Not searched:** the data of the Palomar registry, and all code on GitHub. Other projects with "Navier-Stokes" in the name exist that we did not open.

A search by names can miss a theorem that is written in another way.

## The mathematics, at the source

| Source | What we saw | What it says |
|---|---|---|
| T. M. Elgindi and I.-J. Jeong, *The incompressible Euler equations under octahedral symmetry*, [2001.07840](https://arxiv.org/abs/2001.07840), January 2020 | the source text | **the statement for Euler.** They call it well known that the equations respect turns and mirrors. They write: "symmetry breaking can only occur from non-uniqueness". They also name the slip condition `u · n = 0` on the mirrors |
| M. E. Brachet, D. I. Meiron, S. A. Orszag, B. G. Nickel, R. H. Morf, U. Frisch, *Small-scale structure of the Taylor–Green vortex*, J. Fluid Mech. 130 (1983), 411–452, [doi](https://doi.org/10.1017/S0022112083001159) | the summary at Crossref | **the walls.** Without friction the flow is shaped by "symmetries which confine the flow to an impermeable box with stress-free boundaries" |
| M. D. Bustamante and M. Brachet, Phys. Rev. E 86 (2012), 066302, [1112.1571](https://arxiv.org/abs/1112.1571) | the source text | the mirrors `x, y, z = 0, π` of this flow. On them the velocity is parallel to the plane. They are "the sides of the so-called impermeable box" |
| H. Chen, S. Liang, T.-P. Tsai, [2306.16480](https://arxiv.org/abs/2306.16480), June 2023 | the source text | **the way back:** a flow beside a flat slip wall without wall friction can be continued by a mirror. For the Stokes equations. They call it "well known to experts". A remark there says that it fails for a wall to which the fluid sticks |
| J. Han, Y. Wang, C. Xie, [2312.10382](https://arxiv.org/abs/2312.10382) | the source text | the same mirror for steady Navier–Stokes flows between two slip walls |
| T. Gallay and S. Slijepčević, *Energy bounds for the two-dimensional Navier-Stokes equations in an infinite cylinder*, [1308.1544](https://arxiv.org/abs/1308.1544), August 2013 | the source text | **row Q for a strip in the plane:** without force, the only flows that repeat in time are constant winds. Their strip is endless, so it is harder than our box |

**Named in the task, but not confirmed.**

- **G. I. Taylor and A. E. Green, 1937**, *Mechanism of the production of small eddies from large ones*, Proc. R. Soc. A 158, 499–521, [doi](https://doi.org/10.1098/rspa.1937.0036). We saw the record and a part of the summary. That part does not speak of mirrors or walls. The flow has their name, but we cannot say that they used the mirrors as walls.
- **D. Ebin and J. Marsden, 1970**, *Groups of diffeomorphisms and the motion of an incompressible fluid*, Ann. of Math. 92, 102–163, [doi](https://doi.org/10.2307/1970699). We saw only the record. We found no source that credits a theorem on symmetry to this paper. **A page should not name it for that.**

## If row P becomes an entry

- Name `mirror_invariant` by `chubbybrookloachh` on the page, with its date. Say what it covers and what ours adds.
- Say "a wall that lets the fluid slide along it". A fluid with friction sticks to a real wall, and this is another condition.
- `v_k = 0` on the plane is what the theorem says. That no drop crosses the plane needs a further step, on the paths of the drops.
- The proof needs uniqueness on `0 ≤ t ≤ T`. Our `nearby_starts` gives it for every `ν ≥ 0`, so without friction too.
- `periodic_uniqueness` is not enough by itself: it speaks of flows for all times `t ≥ 0`.
