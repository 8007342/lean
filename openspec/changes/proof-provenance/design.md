# Design

Status: proposal, 2026-12-20. Three designers worked at the same time; each wrote one part:

| Part | Question |
|---|---|
| [journal.md](journal.md) | What is recorded, what a snapshot is, how to resume and compare |
| [centicolons.md](centicolons.md) | Can the CentiColon score be trusted, and how to grade an unfinished proof |
| [ledger-core.md](ledger-core.md) | The grading rules shared with Tillandsias, proved in Lean |
| [centilean.md](centilean.md) | CentiLEAN: how a search for a proof stands, and what may not be claimed |
| [website.md](website.md) | How a visitor reads the result and walks the process backwards |

This file settles where they meet. Where it differs from a part, this file wins.

## Decisions across the parts

| Topic | Decision |
|---|---|
| **Lemma names** | The public journal names lemmas by Lean declaration. Only the telemetry sent to a collector numbers them |
| **Plan** | `lean.plan` lists the lemmas and their intended dependencies. The real dependencies come from `CheckProof.lean --tree` |
| **Statement changes** | A new span, `lean.statement`, is recorded whenever the lock file changes. Pages always show it open |
| **Progress data** | Each snapshot span carries: closed lemmas, open lemmas, the largest open share, plan number and regime |
| **Main figure shown** | Counts, such as "5 of 7 lemmas closed, plan 3". Never a percentage, gauge or trend line |
| **Counting gaps** | By the lemma tree, not by `sorry` warnings |
| **Verdict** | Only `scripts/check_proofs.lua` decides `proved`. Nothing here feeds it |
| **Branches** | Runs use a branch and are merged with a merge commit, never squashed |
| **The Erdős 1084 run** | Kept and labelled "conditions not registered beforehand". Its interim lines are converted once |

## What we learned about CentiColons

Proved about a Lean model that matched the real scorer on 800 random inputs (details in centicolons.md):

- **Sound** when ids are unique and the weights total less than 2^64: earned never exceeds the total, and
  fixing a check never lowers the score.
- **Not enforced:** a repeated id can hide a failure, and adding a failing line can even raise the score.
  A weight of 0 also hides a failure.
- **False claim found:** the regime does not change whenever the denominator does.

Our own ledger therefore refuses repeated ids, zero weights and unknown statuses. The findings were sent
to the Tillandsias coordinator on 2026-12-20.

## The operator's answers (2026-12-20)

| Question | Answer |
|---|---|
| What the journal may publish | Goals, tried steps, dead ends, summaries, model names, token counts. Never transcripts or the operator's messages |
| Work nobody has reviewed | Published, with the words "No human has proof-read this yet" |
| First line for known results | "Known result. It was not first proved here." |
| Name of the grade | "Lemma ledger". Together with the Tillandsias maintainers, decide whether it can become part of CentiColons for every project, or is too different |
| Token budget for the fair comparison | About 16 million |
| Maths on the pages | LaTeX and Lean, both pretty-printed, with the metrics and the way back |

## First version as built

- Pages are generated in the forge and committed. The deploy build needs no Lean and no git history.
- The generator is a Node script, not Lua: the maths (Temml) and Lean colouring (Shiki) are Node libraries.
- The steps shown on a page live in `lean/journal/<run>/steps.json`, next to the spans. They become
  `lean.snapshot` and `lean.decision` spans with task 1.2.

## Order of work

The privacy check comes first, because the repository is public and pushed history is never rewritten.
Pages come before the ledger, because they are useful with the data that exists today.
