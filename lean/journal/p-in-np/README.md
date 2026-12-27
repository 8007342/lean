# P is contained in NP: how the proof came about

Written after the run, on 2026-12-27, from the git history, `plan/p-in-np.md` and the notes in `research/lean/`. The times are those of the commits
(UTC). They say when a part was recorded, not how long it took. The theorem is on the board as `p-in-np`.

- **Known before starting:** yes. Stephen Cook's description of the prize problem for Clay calls it trivial and gives the argument in one sentence.
- **Not the prize problem:** that one asks whether P and NP are equal. This is the easy direction, and says nothing about the other.
- **Why prove it:** as a test of the definitions. `research/lean/p-np-review.md` shows how a small change in them makes NP empty.
- **The models may have seen proofs** in training. This was no test of finding new mathematics.

## Who did what

All of them are AI agents.

| Step | Says | Where | Who |
|---|---|---|---|
| Definitions | decision problems, polynomial time, P, NP | `Defs/PNP.lean` (first in a draft) | GitHub Copilot |
| Review | each definition judged; how each could go wrong | `research/lean/p-np-review.md` | Antigravity |
| Plan | a machine inside a machine, in seven steps N1 to N7 | `plan/p-in-np.md` | Claude |
| N1 to N3 | a larger machine runs the old one, step by step | `PNP/Wrapper.lean` | GitHub Copilot |
| N4 to N6 | the program that skips the second string, and its time | `PNP/Wrapper.lean` | GitHub Copilot |
| N7 | P lies in NP | `PNP/Inclusion.lean` | GitHub Copilot |
| Tests | the constant questions are in P, one of them in NP directly | `PNP/Test.lean` | GitHub Copilot |
| Test | "is the first bit 1?" is in P, and by the theorem in NP | `PNP/Test.lean` | a subagent of Claude |
| Afterwards | a question in P and its opposite are both in NP: `mem_NP_and_complement_of_mem_P` | `PNP/Complement.lean` | GitHub Copilot |
| Board | the locked statement, the texts, the cards | `Statements/PInNP.lean` | a subagent of Claude |

The proof was moved out of the draft file without a change to its steps. The definitions kept their Lean code and got new comments.

| Commit | Recorded | What |
|---|---|---|
| `db80897` | 2026-12-26, 22:52 | the definitions |
| `3f66962` | 2026-12-26, 23:20 | the review |
| `2d13a4f`, `cc3305f` | 2026-12-26, 23:31 and 2026-12-27, 00:00 | the constant questions |
| `0dc03f1` | 2026-12-27, 00:50 | a first form of N1 |
| `9acf0b5` | 2026-12-27, 00:56 | the plan |
| `7a6a273`, `5756f3e`, `c3c1968` | 2026-12-27, 01:07 to 01:13 | N1 to N3 in general form |
| `9815aef`, `96b589a`, `9d60e1d`, `ae9aa59` | 2026-12-27, 01:33 to 02:15 | N4 and N5 |
| `62de334` | 2026-12-27, 02:40 | N6 |
| `ac1259b` | 2026-12-27, 03:01 | N7 |
| `6220df0`, `daa6a02` | 2026-12-27, 03:57 and 04:13 | the opposite question |

## The definitions, looked at once more before the lock

Read against Mathlib's `Computable.lean`, `Encoding.lean` and `StackTuringMachine.lean` on 2026-12-27. Nothing wrong was found.

- **The time** is a polynomial in the length of the encoded input: `time.eval (ea a).length`. For the checker that is the length of `x` plus the length of `w`.
- **The certificate** is limited by a polynomial in the length of `x`. The polynomial and the checker are chosen before `x`.
- **Finite machines.** Stacks, labels and memory are finite. Mathlib asks for a finite alphabet only on the input stack. The other stacks start empty, and
  each `push` writes a value of a function on the finite memory. So only finitely many symbols ever occur.
- **Halting.** The machine must reach the exact end: the answer on the output stack, all other stacks empty, the memory as at the start. Clearing up costs time in
  proportion to what was written, so the classes do not change.
- **Stacks and tapes.** One step is a fixed number of stack operations. Two stacks do the work of a tape. So polynomial time means the same as for Turing machines.
  This is well known. It is **not proved here**, and Mathlib proves it without the time.

## Formal proofs elsewhere

Searched on 2026-12-27, after the proof was written. We read statements and definitions, and built none of this code.

| Project | What it has | Machines |
|---|---|---|
| [AItoBit/p-subset-np](https://github.com/AItoBit/p-subset-np) `beaeee1`, 25 September 2026 | `P_subset_NP'`, for the definitions of formal-conjectures. The construction is the one used here: save, erase, restore, run | Mathlib's `FinTM2` |
| [makedotfun/pvsnp](https://github.com/makedotfun/pvsnp) `f814137`, Apache-2.0 | `m2_p_subset_np`, 26 November 2026 (`8d1bc7e`). **Nearly our definitions:** the same machines, `encodingProd` for the pair, a `Polynomial ℕ` for the certificate | Mathlib's `FinTM2` |
| [complexitylib-v1](https://github.com/SamuelSchlesinger/complexitylib-v1) `1d31cd7`, Apache-2.0 | `P_subset_NP`, in the project since March 2026 (`ba60ea0`), first as `P_sub_NP`. NP by machines that may guess | Turing machines with several tapes |
| [cslib-frontier](https://github.com/cslib-community/cslib-frontier) `f84aa21` | `P_subset_NP`, for every way to write inputs in bits | those of CSLib |
| [formal-conjectures](https://github.com/google-deepmind/formal-conjectures) `d3dbc6f`, Apache-2.0 | the statement, with `sorry` and a link to AItoBit's proof | Mathlib's `FinTM2` |
| [LeanMillenniumPrizeProblems](https://github.com/lean-dojo/LeanMillenniumPrizeProblems) `603053d`, Apache-2.0 | `P_subset_NP` under a condition: machines may be run one after the other | Mathlib's `FinTM2` |
| abs0luty/p-vs-np `2e22d89`, bryanweaver/lean-p-np `f81f56d`, mkduong-ai/p-vs-np-lean `4d1b0ee`, solresol/lean-np-hardness `8c84bfb` | the theorem | tape machines of their own; the last one Mathlib's |
| [Cook_Levin](https://www.isa-afp.org/entries/Cook_Levin.html), Isabelle, Frank J. Balbach, 8 January 2023, BSD | `P_subseteq_NP` in `NP.thy` | Turing machines with several tapes |
| [coq-library-complexity](https://github.com/uds-psl/coq-library-complexity) `14b5f41`, Rocq, Saarland University | `P_NP_incl` in `NP.v` | a lambda calculus |

leanprover/cslib `2fd7d77` and Mathlib `58f6e1a`: we found neither P nor NP there. Not searched: HOL Light, ACL2, and Lean projects that do not name P and NP.

Copilot's notes (`research/lean/p-np-models.md`) name formal-conjectures at `d3dbc6f`. That collection links to AItoBit's proof. The notes do not name the proof, and
nothing records whether Copilot had seen it. The constructions are alike; the Lean code is not the same, and the pair is written in another way.

## Not recorded

- The tokens and the working time of the agents. The commits give no version of Copilot's model.
- The drafts that Lean refused, and what Lean said about them.
- No person has read the statement yet.
