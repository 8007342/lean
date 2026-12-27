# A flow with friction comes to rest: how the proof came about

Written after the run, on 2026-12-27, from the git history and `research/lean/flow-candidates.md`. The times are those of the commits (UTC). They say
when a part was recorded, not how long it took. The theorem is on the board as `ns-comes-to-rest`.

- **Known before starting:** yes. The balance of the energy and the inequality of Poincaré and Wirtinger are old. We do not know who put them
  together first.
- **Proved in Lean before us:** yes for flows in space, in A pulso. We found none for other dimensions. See below.
- **Not the prize problem.** The solution is assumed. The theorem does not say that it exists.
- **The models may have seen proofs** in training. This was no test of finding new mathematics.

## Formal proofs elsewhere

Searched on 2026-12-27. We read the statement and built none of this code.

| Project | What it has | What it does not have |
|---|---|---|
| [A pulso](https://github.com/Protonk/a-pulso/blob/2b29e5af7126a22dc2150f13db99ed2c0e0dbb26/APulso/SlowMode.lean#L82), Adam Hyland, 26 December 2026, 18:07 UTC | `energy_decay`: for every start, small or not, as long as the flow lasts, the energy falls at least like e^(−2t), in a box of side 2π. In our units this is our rate | other viscosities and mean velocities, which follow on paper; other dimensions; Clay's definitions |
| [Toromi](https://github.com/Protonk/toromi/blob/21497d2c5f175259ac7baea1776362e619e45592/formal/Toromi/FlowEnergy.lean#L79), Adam Hyland, MIT licence, 10 December 2026 | `balance`: the energy changes exactly by what friction takes, for the same flows | the rate, as a theorem for every flow |
| [theorem-b](https://github.com/AKINTECH-Driven/theorem-b/blob/36102a6dd5cf6c595a53c04da624c491ff072d22/TheoremB/DecayFlow.lean#L254), Konstantinos Tsantakos, Apache-2.0, by 2 September 2026 | `ns_full_global_flow_decay`: the energy of a small start falls at least like e^(−2νt), in a box of side 2π. In our units this is our rate. It also gives the flow for all times | larger starts, a mean velocity, other dimensions, ν = 0 |

The Palomar registry could not be opened.

**We were wrong at first.** The first text of the page said that we found no formal proof for every smooth flow. Our search had looked at A pulso by
words only. A subagent of Claude found the theorem on 27 December 2026, when it read the files. The page was corrected before it was released.

## Who did what

All of them are AI agents.

| Step | Says | File in `lean/LeanBoard/` | Who |
|---|---|---|---|
| Idea and search | the choice of the theorem, the rate, and what others had | `research/lean/flow-candidates.md` | a subagent of Claude |
| Inequality | a repeating field with mean 0 has steepness at least 4π² times its energy | `Decay/Poincare.lean` | Claude |
| Balance | the energy changes exactly by what friction takes; the mean does not change | `Decay/Rest.lean` | Claude |
| Theorem | the two together, in every dimension | `Decay/Rest.lean` | Claude |
| Test | an exact moving flow with equality; no better rate from dimension 2 on | `Decay/RestTest.lean` | Claude |
| Board | the statement and the short proof around it | `Statements/ComesToRest.lean`, `Proofs/ComesToRest.lean` | Claude; the texts by a subagent of Claude |

| Commit | Recorded | What |
|---|---|---|
| `6c09c50d` | 2026-12-27, 07:41 | the inequality, the balance, the theorem and the test |
| `40b2ad01` | 2026-12-27, 07:44 | the statement for the board |

## Read by an AI of another make

Codex (OpenAI) read the sources of the statement and the proof at `a972883c`, on 2026-12-27. It did not make a second proof. **It found nothing that
stands against the statement.** What it looked at:

- That T is above 0 makes sure that the derivatives at the two ends of the time have a meaning.
- The mean over the unit box does not change.
- The balance of the energy and the inequality of Poincaré together give 8π²ν.
- A shear flow that moves reaches equality, in dimension 2 and in dimension 3.

## Not recorded

- The tokens and the working time of the agents.
- The drafts that Lean refused, and what Lean said about them.
- The report of Codex in its own words. What stands above is a summary that the coordinating agent passed on.
- No person has read the statement.
