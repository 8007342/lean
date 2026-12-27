# What reduces to an easy problem is easy: how the proof came about

Written after the run, on 2026-12-27, from the git history, `plan/p-reductions.md` and `research/lean/composition-prior-art.md`. The times are those of
the commits (UTC). They say when a part was recorded, not how long it took. The theorem is on the board as `reduction-to-p`.

- **Known before starting:** yes. It is Proposition 1(a) in Stephen Cook's description of the prize problem for Clay.
- **Proved in Lean before us:** yes, several times. See below. We learned it from a search before the second half of the proof was written.
- **Not the prize problem.** The theorem says nothing about whether P and NP are equal.
- **Why prove it:** the library needs it in its own form. It is the base for every later statement about reductions.
- **The models may have seen proofs** in training. This was no test of finding new mathematics.

## Who did what

All of them are AI agents.

| Step | Says | File in `lean/LeanBoard/` | Who |
|---|---|---|---|
| Plan | run the first machine, carry the word over, run the second; bound the length of the word | `plan/p-reductions.md` | GitHub Copilot |
| Definitions | what a reduction is | `Defs/Reductions.lean`, first in a draft | GitHub Copilot; moved and explained by Claude |
| Length | a machine writes at most a fixed number of symbols in a step | `PNP/Reductions.lean` | GitHub Copilot |
| First machine | it runs inside a larger one, and goes on where it would halt | `PNP/Reductions.lean` | GitHub Copilot |
| Search | who proved this before | `research/lean/composition-prior-art.md` | Claude; finished by a subagent of Claude |
| Handoff | the word is carried over in two passes | `PNP/Composition.lean` | Claude |
| Second machine, time, theorem | the run of both, the polynomial, A is in P | `PNP/Composition.lean` | Claude |
| Tests | empty word, order of the word, exact count of steps, questions with no reduction between them | `PNP/CompositionTest.lean` | Claude |
| Attack | no fault found in the statement or the proof | `research/lean/composition-attack.md` | Codex |
| Board | the statement and the short proof around it | `Statements/ReductionToP.lean`, `Proofs/ReductionToP.lean` | Claude; the texts by a subagent of Claude |

| Commit | Recorded | What |
|---|---|---|
| `db808971` | 2026-12-26, 22:52 | the draft with the definition of a reduction |
| `f69b31fb` | 2026-12-27, 04:24 | the plan |
| `856f0959` | 2026-12-27, 04:50 | the bound for the length |
| `8180366f`, `f64405c5`, `9c686594`, `4197db46` | 2026-12-27, 05:23 to 06:22 | the first machine inside the larger one |
| `b473e0eb` | 2026-12-27, 07:34 | the search for earlier proofs |
| `a6a7afb3` | 2026-12-27, 07:37 | the handoff |
| `dc2ab603` | 2026-12-27, 07:38 | the second machine, the time, the theorem, the tests |
| `520569c4` | 2026-12-27, 07:39 | the statement for the board |
| `94338245` | 2026-12-27, 07:42 | the attack |

## Formal proofs elsewhere

Searched on 2026-12-27. We read statements and built none of this code. The full table is in `research/lean/composition-prior-art.md`.

| Project | What it has | Machines |
|---|---|---|
| [solresol/lean-np-hardness](https://github.com/solresol/lean-np-hardness/blob/8c84bfbe0b077f2aa9267b56e86aa78cc8803ca6/LeanNPHardness/ComplexityClasses.lean#L100), commit `744c3b4`, 24 August 2026 | `InP.of_reduction`: our theorem, for every way to write inputs in symbols | Mathlib's `FinTM2` |
| [lean-np-complete](https://github.com/starpos/lean-np-complete/blob/72a959ca6179763ede06f869588fc400b659fc32/NPComplete/CookLevin/Classes.lean#L95), Takashi Hoshino, public since 29 October 2026, Apache-2.0 | `InP.of_reduction`: the theorem | Mathlib's machines with one tape |
| [open-math-agents](https://github.com/lefttosolve2/open-math-agents/tree/8afc9a70198f3af27315ea64c3e877808f5e045a) | `comp_mem_P`: the theorem in other words. We could not read the date of the file | Mathlib's `FinTM2` |
| [LeanMillenniumPrizeProblems](https://github.com/lean-dojo/LeanMillenniumPrizeProblems/blob/603053d/Problems/PVersusNP/Millennium.lean#L339) | `source_in_p`, under the condition that machines may be run one after the other. [Joshua Tan](https://github.com/JoshuaTan42/millennium-cook-levin/blob/879c4835640119ad009abeb62ebd7a96f87eb9e8/Comp.lean#L601) proved that condition, 5 October 2026 | Mathlib's `FinTM2` |
| [descriptive-complexity](https://github.com/PierreSenellart/descriptive-complexity/blob/675b4309f9e0f8c7ac6ac6c2c7a8b8c2f259449e/DescriptiveComplexity/FixedPointReductionClosure.lean#L136), Pierre Senellart, 27 August 2026 | `mem_PTIME_of_lfpReduction`: the same idea for reductions written in logic | none: classes by logic |

## Not recorded

- The tokens and the working time of the agents, and the version of the model that Copilot used.
- The drafts that Lean refused, and what Lean said about them.
- No person has read the statement yet.
