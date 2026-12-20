# Proof Progress

## Purpose

Describe how far an unfinished proof has come without suggesting how likely or how close success is.

## ADDED Requirements

### Requirement: Only checked lemmas count
A lemma SHALL count as closed only when nothing it depends on contains `sorry` or an axiom beyond the
standard three.

#### Scenario: a lemma that uses an unproved lemma
- **WHEN** a lemma's own proof is complete but it uses one with a gap
- **THEN** it does not count as closed

### Requirement: Splitting earns nothing
Splitting an open lemma into open pieces SHALL NOT change the measured progress.

#### Scenario: a trivial split
- **WHEN** an open lemma is replaced by ten open lemmas
- **THEN** the ledger's earned and total values stay the same

### Requirement: Ledger input is strict
The ledger SHALL refuse repeated ids, zero weights and unknown statuses.

#### Scenario: a repeated id
- **WHEN** one lemma appears twice, once closed and once open
- **THEN** the ledger is refused, not scored

### Requirement: Progress is not presented as a chance
Progress SHALL be shown as counts with units. It SHALL NOT be shown as a probability, a time left or a
proof of correctness.

#### Scenario: one hard lemma left
- **WHEN** nine of ten lemmas are closed
- **THEN** the page shows the count and names the open lemma, with no percentage

### Requirement: Progress never decides a status
A progress value SHALL NOT make a problem `proved`.

#### Scenario: every lemma closed
- **WHEN** all lemmas are closed but the full check has not passed
- **THEN** the problem is not `proved`
