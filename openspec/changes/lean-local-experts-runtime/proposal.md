# Proposal

## Why

The board's promise is that `proved` means Lean checked it. Today a custom axiom, a hand-typed
status or a quietly weakened statement could all reach the board as `proved`. Agents also have no
way to find Mathlib lemmas by meaning, and several Millennium problems gained machine-checked
claims in 2026 that the board cannot show accurately.

## What Changes

- **BREAKING:** `proved` requires the three standard axioms only, a statement identical to a
  trusted, hash-locked statement file, and a kernel replay. `lean/problems.json` may no longer say
  `proved`.
- Trusted statements and untrusted proofs live in separate files. Statements get vacuity tests and
  a recorded human review.
- The board shows separately: checked here, proved elsewhere, claimed, accepted, and whether a
  person reviewed the statement.
- Proof attempts follow a bounded loop and leave a record of what blocked them.
- Local experts for Lean: Lean's own tools first, then a Mathlib lemma finder whose every answer is
  confirmed with `#check`.
- Local prover and critic models are optional, come last, and never decide a status.

Out of scope: proving an open Millennium problem, outward submissions, downloading models without
the operator's consent, and changing the maths renderer.

## Capabilities

### New Capabilities
- `lean-experts`: how agents get Lean and Mathlib answers locally, how answers are validated, and
  how proof attempts are bounded.

### Modified Capabilities
- `lean-project`: the rule for `proved`, trusted statement files, vacuity tests and review.
- `lean-progress-board`: statuses become derived, and external claims are shown separately.

## Impact

- **Code:** `scripts/export_problems.dart`, `lean/` layout, `lean/problems.json`,
  `assets/problems.json`, `lib/src/problem.dart`, `lib/src/board_page.dart`, tests.
- **Rules:** `CLAUDE.md` sections 2 and 3, and `AGENTS.md`.
- **Tillandsias (separate repository):** Lean MCP start, `experts_retrieve` endpoint, `bwrap` in the
  Lean image, project-declared corpora. Phases 0 and 1 need none of these.
- **Operator:** the decisions in `design.md`, section 13.
