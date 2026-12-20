# Proposal

## Why

A finished Lean proof says nothing about how it was found. The operator wants the whole process kept,
so that others can walk it backwards, resume it, learn from its dead ends and test whether this way of
working is really faster. Erdős 1084 was the first run with a journal; it showed what is missing.

## What Changes

- Every proof run keeps a public journal of plans, attempts, dead ends, checks and costs, linked to
  git commits and stored as OpenTelemetry-style spans.
- A snapshot is a pushed commit that compiles with only `sorry` gaps and still states the locked
  theorem. Any snapshot can be resumed.
- A privacy check runs before a journal is committed.
- Progress is shown as counts of checked lemmas, with a CentiColon-style ledger behind them. It is
  never shown as a chance of success.
- lean.tlatoani.net gets a page per problem: the problem, how far to trust the result, the explanation
  beside the Lean code, then the process from the end back to the start.
- Runs can be compared fairly: conditions are written down first and every run is reported.

Out of scope: publishing raw transcripts, running Lean in the browser, and any change to how a proof is
accepted.

## Capabilities

### New Capabilities
- `proof-journal`: what is recorded about a proof run, how it is resumed and compared, and what stays
  private.
- `proof-progress`: how unfinished proofs are measured and what the numbers may claim.
- `problem-pages`: the public page for each problem and the process behind it.

### Modified Capabilities

## Impact

- **New:** `scripts/journal.lua` (replaces the interim `scripts/trace.lua`), a page generator,
  `lean/roles/`, `lean/explain/`.
- **Changed:** `lean/CheckProof.lean` gains a lemma-tree mode; `lean/problems.json` gains fields for
  outside results; the board links to the pages.
- **Tillandsias (separate repository):** a telemetry collector, and fixes to the CentiColon scorer.
