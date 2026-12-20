# Tasks

Reasons are in `design.md` and the three parts. Phase 1 comes before any new journal is pushed.

## 1. Journal and privacy check

- [ ] 1.1 `journal.lua lint`: allowed fields only, private data refused, with tests that plant each kind
- [ ] 1.2 Convert the Erdős 1084 lines, labelled as not registered beforehand; retire `trace.lua`
- [ ] 1.3 `journal.lua snapshot`: check validity, record it, print the commit trailers
- [ ] 1.4 `journal.lua resume` and `trace`
- [ ] 1.5 Emit `lean.check` from `check_proofs.lua`
- [ ] 1.6 Add the lint to the gates in `CLAUDE.md`

## 2. First problem pages

- [ ] 2.1 Add fields for known results and outside proofs to `lean/problems.json`
- [ ] 2.2 Generate one page per problem, with the sentence table and its tests
- [ ] 2.3 Add the process from the journal and the files at each snapshot
- [ ] 2.4 Link the board to the pages, and check them on a phone-sized screen
- [ ] 2.5 Operator: open the registry entry for the stronger Erdős 1084 result and confirm it
- [ ] 2.6 Write the Erdős 1084 explanation, each step linked to its lemma

## 3. Lemma ledger

- [ ] 3.1 `CheckProof.lean --tree`: each lemma, its dependencies and whether it is closed
- [ ] 3.2 The ledger: strict input, fixed budget, plan changes named
- [ ] 3.3 Gate cases: a split earns nothing; a repeated id is refused
- [ ] 3.4 Show the counts on the pages

## 4. Fair comparison

- [ ] 4.1 Commit the planner and prover role prompts
- [ ] 4.2 Choose the set of theorems and the number of runs (operator: the budget)
- [ ] 4.3 Push the conditions, then run one agent against the team at equal budget
- [ ] 4.4 Report every run

## 5. Later

- [ ] 5.1 Export to a collector, once Tillandsias has one
- [ ] 5.2 MathML, a bundled Lean font and highlighting
- [ ] 5.3 Harborth's exact formula for Erdős 1084, as the first hard run
