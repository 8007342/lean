# Smooth flows in the plane: how the proof came about

Written after the run, on 2026-12-26, from `plan/ns-2d.md`, `plan/fleet.md` and the git history. The times are those of the commits (UTC): they
say when a part was recorded, not how long it took. The theorem is `ns2d_global_regularity`, on the board as `ns-plane-global`.

- **Known before starting:** the theorem itself. Clay's text on the prize problem says that it has been known for a long time in two
  dimensions, and names Olga Ladyzhenskaya's book of 1969. It adds that this gives no hint about three dimensions.
- **Not the prize problem:** that one is about three dimensions. Nothing here is a step towards it.
- **Formal proofs elsewhere:** on 2026-12-26 we found none for smooth flows (`research/lean/ns-2d-prior-art.md`). That search missed Tau Ceti.
  Since 2026-12-10 it has a Lean proof for flows in the whole plane, in an averaged sense, which keep the smoothness in space of their start.
  We found it on 2026-12-27 (`research/lean/prior-art-2026-12-27.md`). It also
  missed a proof in open-math-agents, of 19 December 2026. It is for flows in space that are the same at every height, and the plane is a special case
  (`research/lean/height-claude-prior-art.md`).
  Another close one is Weinan Wang's Lean proof that weak solutions exist in the plane, in bounded regions (arXiv 2609.33033).
- **The models may have seen proofs** in training. This was no test of finding new mathematics.

## Who did what

All of them are AI agents. The names of the steps are those of the plan.

| Step | Says | File in `lean/LeanBoard/NS2D/` | Who |
|---|---|---|---|
| Plan | the way in 15 steps, each stated in Lean before any proof | `plan/ns-2d.md`, `lean/LeanBoard/Drafts/NS2D.lean` | Antigravity |
| Shared definitions | waves, sums of squares, the system with finitely many waves | `Defs.lean` | Antigravity's draft, put in one file by Claude |
| L1 | the flow of heat | `Heat.lean` | Antigravity |
| L3 | sums over all waves; a bound for products | `SobolevTorus.lean` | a subagent of Claude |
| L4 | Ladyzhenskaya's inequality on the periodic square | `LadyzhenskayaTorus.lean` | a subagent of Claude |
| L5 | no total effect on energy and enstrophy | `GalerkinCancel.lean` | a subagent of Claude |
| L6 | the system with finitely many waves has a solution for all time | `GalerkinODE.lean` | a subagent of Claude |
| L7 to L10 | bounds that do not depend on the number of waves | `AprioriH1.lean`, `AprioriH2.lean`, `AprioriHm.lean`, `TimeDeriv.lean` | subagents of Claude |
| L11 | from the starting flow to waves | `FourierBridge.lean` | Antigravity |
| L12 | the limit | `Compactness.lean` | Antigravity |
| L13, L14 | back to a velocity and a pressure | `Modes.lean`, `Series.lean`, `ModeAlgebra.lean`, `Reconstruct.lean` | subagents of Claude; the split and the definitions by Claude |
| L15 | the parts joined | `Global.lean` | Claude; the draft had it already |
| Test | the theorem used on a flow that moves | `GlobalTest.lean` | Claude and a subagent |

**L1 and L4 are proved, and the theorem does not use them.** L2, planned for Codex, was not needed either: each file proved the few facts
about it that it uses.

Before anybody worked on them, Claude made the statements of L12 to L14 stronger. An infinite sum that does not converge counts as 0 in Lean, so
the planned bounds could have held for no good reason.

## When

| Commit | Recorded | What |
|---|---|---|
| `377eaa7` | 2026-12-26, 22:10 | the plan, with every step stated |
| `3390423` | 2026-12-26, 22:13 | L1 |
| `40b821c` | 2026-12-26, 22:14 | L4 |
| `5697cbb` | 2026-12-26, 22:15 | L5 |
| `900d8f8` | 2026-12-26, 22:16 | L3 |
| `9b635ff` | 2026-12-26, 22:17 | L7 |
| `a8a2daa` | 2026-12-26, 22:18 | L6 |
| `7df7db8`, `1d85097` | 2026-12-26, 22:20 and 22:21 | L9 and L10, given L8 |
| `a9270b9` | 2026-12-26, 22:22 | L11 |
| `665cb31` | 2026-12-26, 22:22 | L8, and with it L9 and L10 |
| `ae58136` | 2026-12-26, 22:24 | L12 to L14 stated more strongly |
| `4f7caf5` | 2026-12-26, 22:28 | L13, L14 and L15, given L12 |
| `694a701` | 2026-12-26, 22:32 | L12, the last one |
| `672a903` | 2026-12-26, 22:52 | the test |

The board entry came afterwards. Its trusted statement says the same as the planned theorem, which was written down before the proof. Its
fingerprint was recorded only after the proof.

## Audit

Codex, another AI agent, audited the statement and the parts of the proof where Lean can mislead: empty conditions, derivatives that do not
exist, sums that do not converge (`research/lean/ns-2d-audit.md`). It found nothing wrong with the statement. It found one mistake in our
words: the step for the second derivatives was described with low and high waves, and the proof orders each pair of waves by size instead.
The page and the story are corrected. No person has read the statement yet.

## Not recorded

- The tokens and the working time of the agents.
- The drafts that Lean refused, and what Lean said about them.
