# Spec delta

## ADDED Requirements

### Requirement: Only needed work
The swarm SHALL start, retry or continue an attempt only if its goal is reachable from an unproved root through viable plans. Direct attempts at
such a goal SHALL stay allowed while its parts are open.

#### Scenario: the goal is proved another way
- **WHEN** a goal is proved and a part of its older plan is needed by no other unproved goal
- **THEN** no attempt at that part starts, and a running one stops and is recorded as `dropped`

#### Scenario: a shared part
- **WHEN** a goal is proved and one of its parts also belongs to a viable plan of another unproved goal
- **THEN** that part stays available

### Requirement: Dropped work is not a failure
An attempt that stops because it is not needed, or because a service or a budget ended, SHALL NOT count as a failed attempt at its goal.

#### Scenario: a dropped attempt
- **WHEN** an attempt is recorded as `dropped`
- **THEN** the failed attempts of its goal and its cap do not change

### Requirement: A run can be replayed from the repository
The journal of a run SHALL hold every split of a goal into parts, without proof text or private data. Reports SHALL NOT depend on files outside
the repository, and SHALL count attempts that belong to no recorded plan separately.

#### Scenario: the cache is gone
- **WHEN** the report is made with an empty temporary folder
- **THEN** it shows the same counts as with the folder

### Requirement: Evidence belongs to one run
Results of attacks and proofs SHALL be kept per run. A result SHALL be used for another goal only if the complete proposition and its
environment are the same, and only after a replay.

#### Scenario: an old hit
- **WHEN** an earlier run refuted a goal and the present run did not
- **THEN** the report of the present run shows its own result

### Requirement: Closed is not checked
Reports SHALL show apart: all parts closed, assembled, and checked by the kernel.

#### Scenario: parts closed only
- **WHEN** every part of a goal is proved and the whole has not been assembled
- **THEN** the goal is shown as ready to assemble, not as proved

### Requirement: Suspect lemmas hold sibling work
When a lemma in a viable plan (including nested sub-plans) is marked `suspect`, the scheduler SHALL hold sibling work in that plan until the suspect is cleared or refuted, matching `Core.lean`'s `advise_work`.

#### Scenario: one lemma in a plan is suspect
- **WHEN** plan `[A, B]` is viable and `A` is marked `suspect`
- **THEN** `ranks()` holds `B` (not leaving it unranked for `swarm.lua` to dispatch) until `A` is confirmed or cleared

### Requirement: Budget ceiling overrides replanning
When `spent >= budget`, `adviseCore` SHALL return `stop` rather than `write a plan`, matching `pick()`.

#### Scenario: all plans refuted at exhausted budget
- **WHEN** a goal has status `needsPlan` and `spent >= budget`
- **THEN** `adviseCore` returns `stop` and does not request another cloud plan

### Requirement: Non-failure events and assembler failures do not consume prover caps
`swarm.lua:history()` SHALL NOT count `dropped`, `sketched`, or `assembler` lines toward a worker's attempt allowance `w.attempts` or `w.after` gate.

#### Scenario: dropped or sketched lines precede a prover attempt
- **WHEN** `attempts.jsonl` records `dropped` or `sketched` entries for a lemma
- **THEN** those entries do not reduce remaining prover attempts or trigger another worker's `after` threshold

### Requirement: Concurrency safety and valid provenance on publish
Shared state updates in `try_sketch` (`sketch/*.count`, `subs.txt`, `sketches.txt`, `attacks.tsv`) SHALL be serialized with `flock`. `publish()` SHALL NOT hardcode a retired branch or historical session trailer and SHALL emit `Prover-Tool:`, `Prover-Model:`, and `Arm:` per `AGENTS.md`.

#### Scenario: concurrent sketching
- **WHEN** two workers sketch sub-lemmas concurrently
- **THEN** sub-lemma IDs and journal/plan lines do not collide or interleave
