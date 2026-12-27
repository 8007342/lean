# What reduces to a problem in NP is in NP: how the proof came about

Written after the run, on 2026-12-27, from the git history, `plan/p-reductions.md` and `research/lean/composition-prior-art.md`. The times are those of
the commits (UTC). They say when a part was recorded, not how long it took. The theorem is on the board as `reduction-to-np`.

- **Known before starting:** yes, a textbook step.
- **Proved in Lean before us:** yes. See below. The plan already named the proof in open-math-agents. The one by solresol was found after our proof.
- **Not the prize problem.** The theorem says nothing about whether P and NP are equal.
- **Why prove it:** the library needs it in its own form, for later statements about NP-complete problems.
- **The models may have seen proofs** in training. This was no test of finding new mathematics.

## The one change to the plan

The plan was a checker that rejects a certificate that is too long. The proof has one that cuts it. Both do the same work: the checker for B never sees
a certificate that does not count. Cutting needs no second kind of answer, so the machines are simpler.

## Who did what

All of them are AI agents.

| Step | Says | File in `lean/LeanBoard/` | Who |
|---|---|---|---|
| Plan | compute f(x), test the length of the certificate, ask the checker for B | `plan/p-reductions.md` | Claude |
| Machines in a row | two machines are one, now with any alphabet between them | `PNP/Composition.lean` | GitHub Copilot and Claude; the wider form by Claude |
| First machine | f(x), with the certificate kept | `PNP/FirstWord.lean` | Claude |
| Second machine | counts up to the value of a polynomial | `PNP/Counting.lean`, `PNP/TableMachine.lean` | Claude |
| Third machine | cuts a word to a length | `PNP/Trim.lean` | Claude |
| Theorem | the new checker, its time, both directions | `PNP/ClosureNP.lean` | Claude |
| Tests | a checker that would be fooled, the empty certificate, the reduction that changes nothing | `PNP/ClosureTest.lean` | Claude |
| Attack | no error found in the statement or the proof | `research/lean/closure-np-attack.md` | Antigravity |
| Board | the statement and the short proof around it | `Statements/ReductionToNP.lean`, `Proofs/ReductionToNP.lean` | Claude; the texts by a subagent of Claude |

| Commit | Recorded | What |
|---|---|---|
| `7d529eaf` | 2026-12-27, 07:41 | machines in a row, with any alphabet between them |
| `95bab294` | 2026-12-27, 07:44 | machines written as tables; the one that counts |
| `6fd063dd` | 2026-12-27, 07:45 | the one that cuts |
| `dd5e058e` | 2026-12-27, 07:47 | the theorem and the tests |
| `e40a4c53` | 2026-12-27, 07:48 | the statement for the board |

## Attacked by an AI of another make

Antigravity (Google) attacked the statement and the proof at `fbc23ae9`, on 2026-12-27. Its verdict: **sound**. The report is
`research/lean/closure-np-attack.md`, commit `dca8957d`. It did not make a second Lean proof. What it looked at:

- The direction: B is in NP, and A is the one that follows.
- The trap of a certificate that is too long, and that cutting closes it in both directions.
- The four machines in a row, and the time of the one that cuts.
- That the tests cover the trap, short and empty certificates, and the reduction that changes nothing.
- That the page says what the Lean statement says, and names the earlier proofs.

## Formal proofs elsewhere

Searched on 2026-12-27. We read these and built none of this code.

| Project | What it has | A certificate that is too long |
|---|---|---|
| [solresol/lean-np-hardness](https://github.com/solresol/lean-np-hardness/blob/8c84bfbe0b077f2aa9267b56e86aa78cc8803ca6/LeanNPHardness/VerifierTransport.lean#L56), commit `dd5df1a`, 8 September 2026 | `InNP.of_reduction`, with Mathlib's `FinTM2` | may never be accepted when the answer is no; this is in the definition |
| [open-math-agents](https://github.com/lefttosolve2/open-math-agents/blob/8afc9a70198f3af27315ea64c3e877808f5e045a/proofs/ComplexityTheory.NP_ne_coNP.R4.H3.lean#L4771), credited to Sy-Zhang; we could not read the date | `np_of_reduces`, with `FinTM2` and nearly our definitions | is rejected by the new checker |
| [descriptive-complexity](https://github.com/PierreSenellart/descriptive-complexity/blob/675b4309f9e0f8c7ac6ac6c2c7a8b8c2f259449e/DescriptiveComplexity/FixedPointReductionClosure.lean#L207), Pierre Senellart | `mem_NP_of_lfpReduction`, in logic, without machines | does not arise |

The Palomar registry could not be searched.

## Not recorded

- The tokens and the working time of the agents.
- The drafts that Lean refused, and what Lean said about them.
- No person has read the statement.
