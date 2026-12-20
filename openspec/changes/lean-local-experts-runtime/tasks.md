# Tasks

Phases 0 and 1 need no new model and no Tillandsias change. Reasons and thresholds are in
`design.md`.

## 1. Phase 0: honest status

- [ ] 1.1 Add a cheat suite that must be rejected: `sorry`, a custom axiom, `native_decide`, a weakened hypothesis, a changed conclusion, a redefined notion, an axiom hidden in a helper, an unlocked file
- [ ] 1.2 Allow only the three standard axioms, and fail the export on a hand-written `proved`
- [ ] 1.3 Try the statement and proof layout on `exists_prime_ge`, in the shape `lake comparator` expects
- [ ] 1.4 Write the Lean checker: axioms, same statement, trusted constants
- [ ] 1.5 Write the Lua runner: lock file, `leanchecker` replay, check report
- [ ] 1.6 Make the export read the report and mark mismatches as stale
- [ ] 1.7 Add the new fields and labels to the board, with widget tests
- [ ] 1.8 Update `CLAUDE.md` sections 2 and 3 and `AGENTS.md` (with the operator's agreement)
- [ ] 1.9 Run every gate: all cheats rejected, all honest proofs accepted

## 2. Phase 1: statements you can trust

- [ ] 2.1 Check whether each roadmap problem is still unproved elsewhere
- [ ] 2.2 Port the roadmap statements with upstream commit and licence
- [ ] 2.3 Add vacuity tests for each statement
- [ ] 2.4 Port Navier-Stokes (A), (B), (C) and (D) as four separate statements, with sanity lemmas
- [ ] 2.5 Add external results with their evidence level
- [ ] 2.6 Operator: review and approve at least one statement

## 3. Phase 2: proving with Lean's own tools

- [ ] 3.1 Confirm the `lean_*` tools are present in fresh sessions (needs the Tillandsias fix or a restart)
- [ ] 3.2 Write down the proof loop, its limits and the attempt record
- [ ] 3.3 Run it on one roadmap problem until checked or stopped by rule

## 4. Phase 3: Mathlib lemma finder

- [ ] 4.1 Commit the 60-query test set and its held-out split before any tuning
- [ ] 4.2 Export names, signatures and docstrings from the pinned Mathlib
- [ ] 4.3 Build the index as a queued job, through a Tillandsias project corpus or the fallback tool
- [ ] 4.4 Confirm each hit with `#check`, and refuse on a stale index
- [ ] 4.5 Keep it only if it beats Lean's own search on held-out queries

## 5. Phase 4: local models (operator's consent for each download)

- [ ] 5.1 Test the statement critic on 40 pairs with the model already installed
- [ ] 5.2 Operator: decide on Goedel-Prover-V3 Q4 (16.8 GB)
- [ ] 5.3 Compare it with automation alone on 20 known theorems; drop it if it adds nothing

## 6. Phase 5: Navier-Stokes ladder

- [ ] 6.1 Prove the scaling symmetry
- [ ] 6.2 Prove the energy cancellation
- [ ] 6.3 Prove Ladyzhenskaya's inequality in 2D
- [ ] 6.4 Test PDEAtlas against v4.37.1 and decide whether to depend on it
- [ ] 6.5 Decide on the large goal: 2D global regularity for smooth data

## 7. Requests to Tillandsias (operator decides)

- [ ] 7.1 Lean MCP server: survive the first-use image build
- [ ] 7.2 `experts_retrieve`: always resolve endpoint and model as a pair
- [ ] 7.3 Add `bwrap` to the Lean image, then test `lake comparator`
- [ ] 7.4 Let a project declare its own expert corpus, refusal floor and validator
