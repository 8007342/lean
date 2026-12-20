# Problem Pages

## Purpose

Let anyone read a result, judge how far to trust it and follow the process that led to it, on a phone and
without special software.

## ADDED Requirements

### Requirement: One page per problem
Every problem on the board SHALL have its own page with a stable address, readable without JavaScript.

#### Scenario: a shared link
- **WHEN** someone opens a problem's address on a 390x844 screen
- **THEN** the problem, its result and its Lean statement appear in that order

### Requirement: Trust comes before explanation
The page SHALL say, before any explanation, whether the proof was checked here, whether a person reviewed
the statement, and whether the result was already known.

#### Scenario: a known result
- **WHEN** a problem's result was proved before
- **THEN** the page says so in its first line about the result

### Requirement: Explanation is kept apart from checked code
Prose and LaTeX SHALL be labelled as not checked by Lean. Only Lean declarations SHALL carry a check mark.

#### Scenario: an explained step
- **WHEN** a step of the explanation is shown
- **THEN** it links to its Lean lemma and carries no check mark itself

### Requirement: The process can be followed backwards
The page SHALL show the recorded steps from the final check back to the first plan, including dead ends,
and SHALL offer the Lean files as they were at each snapshot.

#### Scenario: opening an earlier state
- **WHEN** a reader opens a snapshot
- **THEN** they see its Lean files and the commit to continue from
