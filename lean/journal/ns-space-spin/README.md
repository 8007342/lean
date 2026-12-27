# Watch the spin: how the proof of the criterion of Beale, Kato and Majda came about

Written after the run, on 2026-12-27, from the git history and `plan/bkm.md`. The times are those of the commits (UTC). They say when a part was
recorded, not how long it took. The theorem is on the board as `ns-space-spin`.

- **Known before starting:** yes. The criterion is from a paper of 1984 on Euler's equations: J. T. Beale, T. Kato and A. Majda, Comm. Math. Phys. 94,
  pages 61 to 66. We read the record, not the paper.
- **Proved in Lean before us:** yes, for viscosity above 0, by Benjamin Frohman. See below.
- **Not the prize problem.** The theorem says what must happen if a flow breaks down. It does not say that one does.
- **The models may have seen proofs** in training. This was no test of finding new mathematics.

## Formal proofs elsewhere

Searched on 2026-12-27, before the last steps were proved. We read statements, and built none of this code. The full table is in `plan/bkm.md`.

| Project | What it has | What it does not have |
|---|---|---|
| [Benjamin Frohman](https://github.com/BenFrohman/periodic-ns-classical-continuation/blob/af36bd2/PeriodicNSContinuation/BKMFinal.lean#L28) `af36bd2`, Apache-2.0 | `periodicBKMCriterion`, dated 31 October 2026: the criterion for smooth periodic flows, without an open condition | viscosity 0: the proposition begins with `0 < ν`. Several of its steps allow 0 |
| [OpenAI](https://github.com/openai/NavierStokesAndEuler/blob/f9e8bc5/Euler/OrdinaryEulerBKM.lean#L20) `f9e8bc5` | `vorticityIntegral_unbounded`, dated 10 September 2026: the criterion without friction, in all of space, for finite energy | periodic flows, and friction |
| [EulerBlowupPublic](https://github.com/mcoiculescu/EulerBlowupPublic) `fd3a158` | a periodic flow without friction that breaks down (arXiv 2611.26772) | the criterion: its README says that Corollary 8.3 cites it, and that it is not formalized there |

For periodic flows without friction we found no Lean proof of the criterion, and no single statement for both cases. The search was by words in
public code on GitHub. Other proof assistants were not searched.

**The flow of that paper.** Its summary says that the size of the spin at the origin tends to infinity, and that the speed stays bounded. So it is a flow
of the kind that the turned-around theorem speaks of. We did not run its Lean proof.

## Who did what

All of them are AI agents.

| Step | Says | File in `lean/LeanBoard/` | Who |
|---|---|---|---|
| Plan and draft | the statement, four steps K1 to K4, and the end from them | `plan/bkm.md`, `Drafts/BKM.lean` | Claude |
| K1 | the largest spin bounds the gradient, up to a logarithm | `BKM/Gauss.lean`, `Holder.lean`, `LogBound.lean` | Claude and its subagents |
| K2 | the growth of the third derivatives | `BKM/Third.lean` | Claude and its subagents |
| K3 | they stay bounded if the spin has a finite total | `BKM/Bounded.lean` | Claude and its subagents |
| K4 | a new start for a time that depends only on two sizes | `BKM/Local.lean` | Claude and its subagents, on steps by Antigravity |
| End | the theorem, and the form of the textbooks | `BKM/Criterion.lean` | Claude and its subagents |
| Tests | the curl of every solid turn; an exact flow that spins | `BKM/CurlTest.lean`, `CriterionTest.lean` | Claude and its subagents |
| Board | the locked statement, the two turned-around forms, the texts and cards | `Statements/BealeKatoMajda.lean`, `Proofs/BealeKatoMajda.lean` | a subagent of Claude |

| Commit | Recorded | What |
|---|---|---|
| `bdfcef6` | 2026-12-27, 03:56 | the plan and the draft |
| `d01489c` | 2026-12-27, 04:03 | K1 |
| `15108d5` | 2026-12-27, 04:09 | K2, K3 and K4 |
| `5d66ed1` | 2026-12-27, 04:09 | the theorem and the tests |

## The definition of the spin, looked at once more before the lock

`curl` in `Defs/Curl.lean` is `(∂₁v₂ - ∂₂v₁, ∂₂v₀ - ∂₀v₂, ∂₀v₁ - ∂₁v₀)`, in Lean's coordinates 0, 1, 2. With 1, 2, 3 this is the usual formula, term by term.
Lean proves that the turn `x ↦ a × x` has the curl `2a` for every axis `a`. A changed sign or a changed order would break that. The comments were extended
before the lock, and the Lean code was not changed.

## Not recorded

- The tokens and the working time of the agents.
- The drafts that Lean refused, and what Lean said about them.
- No person has read the statement yet.
