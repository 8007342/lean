# Lean Progress Board

## Purpose

Show, on a phone first, which problems this project has formalized in Lean and how
far each proof has got.

## Requirements

### Requirement: Problem list with status
The app SHALL list every problem in `assets/problems.json` with its title, source and
one of four statuses: open, statement formalized, partial, proved.

#### Scenario: opening the board
- **WHEN** the user opens the app on a 390x844 screen
- **THEN** a status summary and the problem list appear, each problem with a status colour

### Requirement: Problem detail
Tapping a problem SHALL show its informal statement rendered as LaTeX, its Lean
statement in a monospace code view, and its source URL and licence.

#### Scenario: viewing Erdős 835
- **WHEN** the user taps "Erdős 835"
- **THEN** \chi(J(2k,k)) > k+1 renders as mathematics and the Lean code view is shown

### Requirement: Dependency graph scene
The board SHALL show a Flame scene drawing Mathlib and the problems as a graph, edges
from each problem's dependencies (or Mathlib), animated pulses coloured by status.

#### Scenario: layout fits
- **WHEN** the scene is 360x200
- **THEN** every node lies inside it and every problem has at least one edge
