# Lean Progress Board

## MODIFIED Requirements

### Requirement: Problem list with status
The app SHALL list every problem in `assets/problems.json` with its title, source and
one of four statuses: open, statement formalized, partial, proved. The status SHALL be derived
from this project's own check result.

#### Scenario: opening the board
- **WHEN** the user opens the app on a 390x844 screen
- **THEN** a status summary and the problem list appear, each problem with a status colour

#### Scenario: proved somewhere else
- **WHEN** a problem has a formal proof in another project that was not checked here
- **THEN** its status is not `proved`

## ADDED Requirements

### Requirement: External results shown separately
The app SHALL show formal proofs elsewhere, claims, and acceptance by a named body as separate
labels, each with its source and date. One label SHALL NOT imply another.

#### Scenario: a claimed proof without a prize
- **WHEN** a problem has a formal proof elsewhere and no recorded acceptance
- **THEN** the board shows the proof elsewhere and does not show it as accepted

### Requirement: Evidence for external labels
A label SHALL appear only when its source was opened and read. A result seen only in a search
summary SHALL appear as a note.

#### Scenario: a blocked source
- **WHEN** an external result's source could not be opened
- **THEN** no label is shown for it

### Requirement: Statement review shown
The problem page SHALL say whether a person has reviewed the Lean statement against its source.

#### Scenario: a checked proof of an unreviewed statement
- **WHEN** a proof is checked here and its statement has not been reviewed
- **THEN** the page shows both facts
