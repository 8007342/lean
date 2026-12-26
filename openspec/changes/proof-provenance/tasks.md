# Tasks

Reasons are in `design.md` and the three parts. Phase 1 comes before any new journal is pushed.

## 1. Journal and privacy check

- [x] 1.1 `journal.lua lint`: allowed fields only, private data refused, with tests that plant each kind
- [ ] 1.2 Convert the Erdős 1084 lines, labelled as not registered beforehand; retire `trace.lua`
- [ ] 1.3 `journal.lua snapshot`: check validity, record it, print the commit trailers
- [ ] 1.4 `journal.lua resume` and `trace`
- [ ] 1.5 Emit `lean.check` from `check_proofs.lua`
- [x] 1.6 Add the lint to the gates in `CLAUDE.md`

## 2. First problem pages

- [x] 2.1 Say in `lean/problems.json` what was known before
- [ ] 2.1b Record outside proofs as data, once someone has opened them
- [x] 2.2 Generate one page per problem, with the sentence table and its tests
- [x] 2.3 Add the process from the journal and the files at each snapshot
- [x] 2.4 Link the board to the pages, and check them on a phone-sized screen
- [ ] 2.5 Operator: open the registry entry for the stronger Erdős 1084 result and confirm it
- [x] 2.6 Write the Erdős 1084 explanation, each step linked to its lemma

## 3. Lemma ledger

- [ ] 3.1 `CheckProof.lean --tree`: each lemma, its dependencies and whether it is closed
- [x] 3.2a Prove the rules of a shared grading core in Lean (`lean/Ledger/Core.lean`, `ledger-core.md`)
- [ ] 3.2b Use the core here once Tillandsias has built it: strict input, fixed budget, plan changes named
- [ ] 3.3 Gate cases: a split earns nothing; a repeated id is refused
- [ ] 3.4 Show the counts on the pages

## 3b. CentiLEAN

- [x] 3b.1 Design the metric and prove its rules in Lean (`lean/CentiLean/Core.lean`, `centilean.md`)
- [x] 3b.2 Independent review, and the power of each attack measured on planted false lemmas (`centilean-review.md`, 2026-12-20)
- [x] 3b.2b Second independent review of CentiLEAN v2 theory, `Core.lean`, and Lua runtime (`centilean-review-v2.md`, 2026-12-26)
- [ ] 3b.2c Repair `lean/CentiLean/Core.lean` v2 findings (budget-before-`needsPlan` in `advise`, `usedLive` on proved goals, `reg.Nodup` and `p ≠ []`, nested/multi-goal reachability, `view.suspects` vs `suspectsOf`) and update `centilean.md` status
- [ ] 3b.3 Attack every lemma before provers are paid for it, and record the attacks (including holding sibling work when a lemma is `suspect`; see `swarm-live-work`)
- [ ] 3b.4 Show the state after each step on the pages: closed, open, and what one blunder would cost
- [ ] 3b.5 Show a chance only once a class has 30 resolved forecasts, with a failure among them

## 4. Fair comparison

- [ ] 4.1 Commit the planner and prover role prompts
- [ ] 4.2 Choose the set of theorems and the number of runs (operator: the budget)
- [ ] 4.3 Push the conditions, then run one agent against the team at equal budget
- [ ] 4.4 Report every run

## 5. Later

- [ ] 5.1 Export to a collector, once Tillandsias has one
- [x] 5.2 MathML with a bundled maths font, and Lean highlighting
- [ ] 5.2b A bundled Lean font
- [ ] 5.3 Harborth's exact formula for Erdős 1084, as the first hard run
