# Trouble can only come early: how the proof came about

Written after the run, on 2026-12-27, from the git history and `research/lean/flow-candidates.md`. The times are those of the commits (UTC). They say
when a part was recorded, not how long it took. The theorem is on the board as `ns-space-trouble-early`.

- **Known before starting:** yes, for flows in all of space. Later texts name Jean Leray's paper of 1934 (Acta Mathematica 63). We did not read it.
- **Proved in Lean before us:** yes. Toromi has it for flows that repeat, Tau Ceti for all of space. See below.
- **Not the prize problem.** That the flow stays smooth up to the time in the statement is assumed. What can happen before it is not settled. In
  November 2026 Levent Alpöge and Tristan Buckmaster claimed a flow without outside force that breaks down. A part of their proof is not public yet,
  so it is not checked. The theorem does not say if the claim is right or wrong.
- **The models may have seen proofs** in training. This was no test of finding new mathematics.

## Formal proofs elsewhere

Searched on 2026-12-27. We read the statement and built none of this code.

| Project | What it has | What it does not have |
|---|---|---|
| [Toromi](https://github.com/Protonk/toromi/blob/21497d2c5f175259ac7baea1776362e619e45592/formal/Toromi/LifetimeEndpoint.lean#L31), Adam Hyland, MIT licence, 10 December 2026 | `finite_endpoint_lattice`: flows that repeat, viscosity 1, mean velocity 0, starts that may be less smooth than ours. If the flow ends, it ends no later than 2519/1200 times its energy. In our units that is about E/(742ν³), by hand, so **earlier than our E/(2ν³)** | other viscosities and mean velocities, which follow on paper; Clay's definitions; we did not see the time with a logarithm |
| [Tau Ceti](https://github.com/TauCetiProject/TauCeti/blob/c564c6809e20ce0e993ffd41f1f2b6197a11b1ac/TauCeti/Analysis/PDE/Incompressible/EventualRegularity.lean#L76), 7 December 2026 | flows in all of space, also those that satisfy the equations only in an averaged sense. They are smooth after the time C ν⁻⁵ times the fourth power of the size of the start. Its source is Theorem 4.12 in a review of Leray's work (arXiv 1708.09787) | flows that repeat; the number C |

The Palomar registry could not be opened.

**We were wrong at first.** The first text of the page said that we found no formal proof for flows that repeat. Toromi stood in our own list
(`research/lean/ns-2d-prior-art.md`) with one line, and nobody had read its theorems. A subagent of Claude found the theorem on 27 December 2026, in the
search for `research/lean/certificate-prior-art.md`. Claude read it in the source too. The page was corrected before it was released.

## Who did what

All of them are AI agents.

| Step | Says | File in `lean/LeanBoard/` | Who |
|---|---|---|---|
| Idea and search | the choice of the theorem, the two times on paper, and what others had | `research/lean/flow-candidates.md` | a subagent of Claude |
| Balance | the energy changes exactly by what friction takes | `Decay/Rest.lean` | Claude |
| Slow moment | the steepness is at most ν² at some moment, or the energy would be used up | `Decay/Early.lean` | Claude |
| From there | the theorem on flows with little steepness, and one flow out of two | `Decay/Early.lean`, with `NS3D/SlowFlow.lean` and `NS3D/TimeSet.lean` | Claude; the parts in `NS3D/` are older |
| Two more | a shorter time with a logarithm; a flow for ever exactly when there is one beyond the time | `Decay/Early.lean` | Claude |
| Test | a flow that meets the conditions and is too steep for the theorem on little steepness | `Decay/EarlyTest.lean` | Claude |
| Board | the statement and the short proof around it | `Statements/TroubleOnlyEarly.lean`, `Proofs/TroubleOnlyEarly.lean` | Claude; the texts by a subagent of Claude |

| Commit | Recorded | What |
|---|---|---|
| `6c09c50d` | 2026-12-27, 07:41 | the balance of the energy, for the theorem before this one |
| `e8ab9c35` | 2026-12-27, 07:44 | the proof, with the two further theorems |
| `88c561f5` | 2026-12-27, 07:46 | the statement for the board, and the test |

## Two times, worked out by hand

Water in a box of one metre that repeats, about 10 centimetres per second, viscosity one millionth of a square metre per second, so E = 0.01 in metres
and seconds. The numbers are not proved in Lean; only the formulas are.

| Formula | Time |
|---|---|
| E/(2ν³) | 5 · 10¹⁵ seconds, about 160 million years |
| (1 + ln(4π²E/ν²))/(8π²ν) | about 351 000 seconds, about 4 days |

## Not recorded

- The tokens and the working time of the agents.
- The drafts that Lean refused, and what Lean said about them.
- No AI of another make has attacked the proof yet, and no person has read the statement.
