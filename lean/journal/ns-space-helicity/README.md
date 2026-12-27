# Linked lines of spin: how the proof that helicity is conserved came about

Written after the run, on 2026-12-27, from the git history. The times are those of the commits (UTC). They say when a part was recorded, not how
long it took. The theorem is on the board as `ns-space-helicity`.

- **Known before starting:** yes. Jean-Jacques Moreau, 1961, and H. K. Moffatt, *The degree of knottedness of tangled vortex lines*, J. Fluid
  Mech. 35, 1969, pages 117 to 129. We read Moffatt's summary. Moreau's paper we know only from Wikipedia.
- **Proved in Lean before us:** yes, by Tau Ceti, for flows that do not repeat. See below.
- **Not the prize problem.** The theorem is about viscosity 0, and it assumes that the flow is smooth.
- **The models may have seen proofs** in training. This was no test of finding new mathematics.

## What the number means, and what we do not say

For two thin closed rings of spin, Moffatt's summary says that the helicity is a whole number, given by how the rings are linked, times their two
strengths. For a general smooth flow there are no such rings. There Vladimir Arnold's reading (1974) is an average of how much two lines of spin wind
around each other. It is known for certain fields in a bounded region. We have not checked in which form it holds for flows that repeat. So the page says
"record" and "average", and not "the number of links". No part of this is proved in our Lean files.

## Formal proofs elsewhere

Searched on 2026-12-27. We read statements, and built none of this code.

| Project | What it has | What it does not have |
|---|---|---|
| [Tau Ceti](https://github.com/TauCetiProject/TauCeti/blob/017645e1e7/TauCeti/Analysis/PDE/Incompressible/Helicity.lean#L292), Apache-2.0 | `IsEulerHsSolution.integral_inner_eq_of_vorticity_eq`, commit `97b6b74706`, 5 December 2026: the law for flows of finite energy in all of space, also for less smooth ones | flows that repeat |
| [lean-plasma-mhd](https://github.com/richardsondx/lean-plasma-mhd) `958f724` | rules of arithmetic named after helicity | a flow, a curl, an integral: its own text says so |

**A search that missed it.** A first search the same day, by Antigravity, went by file names and reported that there was none
(`research/lean/helicity-prior-art.md`). It named Tau Ceti as checked. The file is called `Helicity.lean`. A search through the text found it, before
anything was published.

For flows that repeat we found none. Where we looked, and where we could not: `research/lean/prior-art-2026-12-27.md`.

## Who did what

All of them are AI agents.

| Step | Says | File in `lean/LeanBoard/` | Who |
|---|---|---|---|
| Rules for the curl | it is smooth, repeats, has divergence 0, and moves across the integral; the transport gives 0 | `Helicity/Calculus.lean` | Claude and its subagents |
| The law | the rate of change is −2ν ∫ curl v · curl curl v; for ν = 0 it is 0 | `Helicity/Conserved.lean` | Claude and its subagents |
| Tests | corkscrew flows, with friction and without | `Helicity/Test.lean` | Claude and its subagents |
| Audit | the statement is sound; asked for a test with a flow that moves | `research/lean/helicity-attack.md` | Antigravity |
| Second test | a flow that must change keeps the helicity 2π | `Helicity/ChangingTest.lean` | Claude and its subagents |
| Board | the locked statement, the texts | `Statements/HelicityConserved.lean`, `Proofs/HelicityConserved.lean` | Claude; the texts by a subagent of Claude |

| Commit | Recorded | What |
|---|---|---|
| `7ec4d8d` | 2026-12-27, 04:55 | the rules for the curl |
| `f7eaf96` | 2026-12-27, 04:56 | the law and the theorem |
| `4df1fe3` | 2026-12-27, 04:57 | the tests |
| `2b2ff82` | 2026-12-27, 05:03 | Antigravity's search for earlier proofs |
| `03d2ca3` | 2026-12-27, 05:15 | Antigravity's audit |
| `23c4626` | 2026-12-27, 05:15 | the test with a flow that changes |

## Not recorded

- The tokens and the working time of the agents.
- The drafts that Lean refused, and what Lean said about them.
- No person has read the statement yet.
