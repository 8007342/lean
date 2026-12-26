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
