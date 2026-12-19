# Lean Project

## Purpose

Keep the Lean side reproducible and make the board's statuses machine-checked.

## Requirements

### Requirement: Pinned toolchain
`lean/lean-toolchain` and the Mathlib `rev` in `lean/lakefile.toml` SHALL name the
same Lean release.

#### Scenario: fresh build
- **WHEN** `lake exe cache get && lake build` runs in `lean/`
- **THEN** `LeanBoard` builds against prebuilt Mathlib without compiling Mathlib

### Requirement: Status from axioms
`scripts/export_problems.dart` SHALL mark a problem `proved` only when its `decl`'s
`#print axioms` output omits `sorryAx`, and SHALL fail rather than guess when Lean
cannot run (unless `--no-lean` is passed, which checks nothing).

#### Scenario: a sorry remains
- **WHEN** a declaration depends on `sorryAx`
- **THEN** its exported status stays `statement` or `partial`

### Requirement: Provenance
Every problem SHALL carry its source, source URL and licence; statements ported from
google-deepmind/formal-conjectures (Apache-2.0) keep the upstream reference.

#### Scenario: an upstream problem
- **WHEN** a problem is taken from formal-conjectures
- **THEN** its entry names the upstream file and "Apache-2.0"
