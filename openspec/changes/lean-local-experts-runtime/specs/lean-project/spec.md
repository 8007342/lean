# Lean Project

## MODIFIED Requirements

### Requirement: Status from axioms
`scripts/export_problems.dart` SHALL mark a problem `proved` only when its `decl` uses no axiom
other than `propext`, `Classical.choice` and `Quot.sound`, its statement equals the trusted one,
and a kernel replay accepts it. It SHALL fail rather than guess when Lean cannot run, unless
`--no-lean` is passed, which checks nothing new.

#### Scenario: a sorry remains
- **WHEN** a declaration depends on `sorryAx`
- **THEN** its exported status stays `statement` or `partial`

#### Scenario: a custom axiom is used
- **WHEN** a declaration depends on an axiom outside the three allowed
- **THEN** it is not exported as `proved` and the extra axiom is named

#### Scenario: the statement was changed
- **WHEN** a proof's statement differs from the trusted statement
- **THEN** it is not exported as `proved`

## ADDED Requirements

### Requirement: No hand-written proved status
The export SHALL fail when `lean/problems.json` itself says `proved`, with or without `--no-lean`.

#### Scenario: a typed status
- **WHEN** an entry in `lean/problems.json` has status `proved`
- **THEN** the export exits with an error naming the entry

### Requirement: Trusted statement files
Each problem's statement SHALL live in a trusted file, separate from its proof, whose hash is
recorded in a lock file. The check SHALL refuse a trusted file whose hash is not recorded.

#### Scenario: a statement edited during a proof
- **WHEN** a trusted statement file changes without its recorded hash being updated
- **THEN** the check fails and names the file

### Requirement: Vacuity tests
Every trusted statement SHALL have tests showing that its hypotheses can be satisfied and that it
is not settled by simple automation.

#### Scenario: contradictory hypotheses
- **WHEN** a statement's hypotheses cannot all hold
- **THEN** its tests fail before a proof is attempted

### Requirement: Human review of statements
A statement SHALL be shown as reviewed only when a person's approval is recorded for its current
hash. Agents SHALL NOT record approvals.

#### Scenario: an approved statement changes
- **WHEN** an approved statement file is edited
- **THEN** it counts as not reviewed until a person approves the new version

### Requirement: Reproducible check report
Each check SHALL record the toolchain, the Mathlib revision and the hash of every project file it
depended on. The export SHALL treat results as stale when any of those files has changed.

#### Scenario: Mathlib was upgraded
- **WHEN** the Mathlib revision differs from the one in the report
- **THEN** earlier results are exported as stale, not as `proved`
