# Proof Stories

## Purpose

Help people see why a checked result is true, with pictures and motion, without blurring the line between
illustration and proof.

## ADDED Requirements

### Requirement: Two views of one proof
A problem with a story SHALL offer it and the technical record on the same page, side by side on wide
screens and behind a switch on narrow ones.

#### Scenario: on a phone
- **WHEN** a reader uses the switch on a 390x844 screen
- **THEN** the other view opens at the matching step

### Requirement: Diagrams are exact
A picture that shows a mathematical fact SHALL be computed from that fact. Generated images SHALL NOT be
used as diagrams.

#### Scenario: a diagram of points
- **WHEN** a picture shows points at distance 1
- **THEN** their coordinates are at that distance

### Requirement: Motion and sound are the reader's choice
Animations SHALL be pausable and have a still version. Sound SHALL stay off until the reader starts it.

#### Scenario: reduced motion
- **WHEN** a reader's device asks for reduced motion
- **THEN** the still version is shown

### Requirement: The story keeps the trust statements
A story SHALL show how far to trust the result, in the same words as the record.

#### Scenario: an unreviewed proof
- **WHEN** no human has proof-read the statement
- **THEN** the story says so
