# Proposal

## Why

On 2026-12-20 the swarm went on for hours with parts of a plan whose goal was already proved: 80 attempts, 79 failed, 1,064,025 of
2,546,707 recorded tokens (41.8%). Codex found it, Claude recounted it from `lean/journal/swarm-1/attempts.jsonl`. The run's record is also
incomplete: 82 of its 223 failed attempts can only be placed with files in a cache (`lean/.lake/tmp-swarm`).

## What Changes

- The plan of a run (which goal was split into which parts) is written to the journal, so a run can be replayed from the repository alone.
- A worker starts, retries and continues only work that an unproved goal still needs. Direct attempts at a goal stay allowed.
- What a run learned stays with that run, until it is checked again for another.
- The report tells apart: all parts closed, assembled, and checked by the kernel; and it counts attempts that belong to no known plan.

Out of scope: a new run of the swarm (needs the operator), the proofs, the statements, and what `check_proofs.lua` accepts.

## Capabilities

### New Capabilities
- `proof-swarm`: which work the swarm may do, what it must record, and how its results are counted.
