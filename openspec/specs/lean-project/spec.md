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

### Requirement: Earlier proofs elsewhere
Every problem SHALL say whether a formal proof exists elsewhere (`elsewhere.formal`), with the date of the
search. An entry SHALL NOT say that none was found before two things are done. First, a search by the upstream name
in open-math-agents, formal-conjectures-proofs, the Palomar registry and Tau Ceti. Second, an attempt
by an AI agent of another make to refute it. The steps are in `plan/prior-art.md`, section 0.

#### Scenario: a new entry without a known earlier proof
- **WHEN** the search and the attempt to refute it find no formal proof of the statement
- **THEN** the entry says "we found none", with the date and the places that could not be searched, and never "first"

#### Scenario: an earlier proof turns up later
- **WHEN** somebody finds an earlier formal proof of a statement whose page said that none was found
- **THEN** the page names the proof and its author, says that it was wrong before, and credits the finder
