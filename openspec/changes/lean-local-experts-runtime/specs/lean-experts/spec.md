# Lean Experts

## Purpose

Give agents working on this project local, checkable answers about Lean, Mathlib and the project
itself, and keep proof attempts bounded and honest.

## ADDED Requirements

### Requirement: Goals stay on this computer
Expert lookups SHALL NOT send goals, statements or proof text to a search or premise service
outside this computer.

#### Scenario: a lemma search
- **WHEN** an agent looks up a lemma for the current goal
- **THEN** no request carrying the goal goes to an outside search service

### Requirement: Lemma answers confirmed by Lean
A Mathlib lemma answer SHALL contain only names that exist in the project's pinned Mathlib, each
with the signature Lean reports.

#### Scenario: a renamed lemma
- **WHEN** the search finds a name that no longer exists
- **THEN** the name is left out of the answer

### Requirement: Typed refusals
An expert SHALL refuse with a stated reason when nothing relevant is found or its index does not
match the pinned Mathlib revision.

#### Scenario: a topic Mathlib lacks
- **WHEN** an agent asks for a result that Mathlib does not contain
- **THEN** the expert refuses instead of returning the nearest match as an answer

### Requirement: Models never decide a status
Output from a prover, critic or other model SHALL NOT change a problem's status or review state.

#### Scenario: a critic says the statement matches
- **WHEN** a critic model reports a match
- **THEN** the statement still counts as not reviewed

### Requirement: Bounded proof attempts
A proof attempt SHALL stop at a set budget, or at once when it would need a changed statement or a
new axiom, and SHALL record what blocked it.

#### Scenario: no progress
- **WHEN** an attempt reaches its limit without a checked proof
- **THEN** the file still compiles and a record names the blocker

### Requirement: Hand-offs point to pushed work
An agent handing work to another SHALL name a pushed commit and the files that hold the state, and
SHALL NOT rely on the receiver having seen its conversation.

#### Scenario: a lemma is handed over
- **WHEN** a planner gives a lemma to a prover in another session
- **THEN** the prover can start from the named commit and files alone

### Requirement: Telemetry without private data
Agents and tools SHALL emit traces and metrics that contain no goal text, proof text, prompts,
file system paths, host names, user names or addresses.

#### Scenario: a failed attempt
- **WHEN** a proof attempt fails
- **THEN** its telemetry says which role, model and reason, and contains no proof text

### Requirement: Evaluated before use
An index or model SHALL pass a test on held-out examples before agents rely on it.

#### Scenario: a weak lemma finder
- **WHEN** a lemma finder does no better than Lean's own search on the held-out set
- **THEN** it is not put into use
