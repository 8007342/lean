# Proof Journal

## Purpose

Keep the way a proof was found, so that people can retrace it, resume it from any step and compare runs
fairly, without publishing private data.

## ADDED Requirements

### Requirement: Snapshots can be resumed
A snapshot SHALL be a pushed commit whose proof files compile with no errors, allow only `sorry` as a
gap, and state the locked theorem.

#### Scenario: continuing in a new session
- **WHEN** a fresh session checks out a snapshot
- **THEN** the proof compiles and the open lemmas are listed without any other record

#### Scenario: a file that does not compile
- **WHEN** a proof file has errors
- **THEN** it is not recorded as a snapshot

### Requirement: Dead ends are kept
The journal SHALL record each dropped approach with its reason and the last snapshot that contained it.

#### Scenario: a plan is replaced
- **WHEN** a plan is abandoned
- **THEN** a reader can find why, and open the proof as it was before

### Requirement: Steps are linked
Each recorded step SHALL name the step that led to it and the snapshot it produced, if any.

#### Scenario: walking backwards
- **WHEN** a reader starts at the final check
- **THEN** they can follow links back to the first plan

### Requirement: Private data is refused
A check SHALL refuse a journal that contains unknown fields, file system paths, addresses, keys or host
names. Raw transcripts SHALL NOT be committed.

#### Scenario: a path in a summary
- **WHEN** a journal line contains a home directory path
- **THEN** the check fails and names the line without printing the value

### Requirement: Comparisons are registered first
A run used to claim a gain SHALL have its conditions pushed before it starts, and every registered run
SHALL be reported.

#### Scenario: a failed run
- **WHEN** a registered run fails
- **THEN** it still counts in the reported result
