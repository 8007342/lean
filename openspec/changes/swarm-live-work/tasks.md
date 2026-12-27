# Tasks

Owner of groups 1 to 3: Codex (`macuahuitl/lean-2`), `work/4044-swrm`. If no commit is there by the next session, a subagent of Claude takes them.
Claude reviews and merges.

## 1. The record
- [x] 1.1 Copy the plan edges of swarm-1 from `lean/.lake/tmp-swarm` to `lean/journal/swarm-1/plans.jsonl` (first: the cache can vanish)
- [x] 1.2 New runs write the same file; `view` reads it. Test: the same counts with and without the cache
- [x] 1.3 `view` counts orphans on their own line

## 2. Live work
- [x] 2.1 Reachability in `centilean.lua`; test the case G/H of design section 1, in all three states
- [x] 2.2 `swarm.lua`: gate start, retry, running reply and step search; `dropped`, `sketched`, and `assembler` lines excluded from `history()` so they cost neither cap nor `after` nor budget
- [x] 2.3 Reserve a job before it starts and wrap `try_sketch` shared files in `flock`; test with two workers
- [ ] 2.4 Replay swarm-1 through the new rule and record the held share in `plan/bottlenecks.md`
- [x] 2.5 Hold sibling lemmas in `ranks()` when any lemma in a viable plan (or nested sub-plan) is `suspect`; test `[A, B]` with `A` suspect
- [x] 2.6 Check `budget <= spent` before `needsPlan` in `adviseCore`, matching `CentiLean/Core.lean`; test exhausted budget with all plans refuted

## 3. Evidence and counting
- [ ] 3.1 `attacks.tsv` per run; test that an old hit does not hide a later result
- [ ] 3.2 `ready to assemble`, `assembled`, `kernel-checked` apart; waiting time per job
- [x] 3.3 Add `omega`, `grind`, and `aesop` to `centilean.lua:confirm_file` and check for `: error` in `read_confirm`
- [ ] 3.4 Un-hardcode `swarm.lua:publish()` (remove `work/0889-runs` and old session trailer; emit `Prover-Tool:` / `Prover-Model:` / `Arm:`), remove already-applied `scripts/swarm.centilean.patch`, and fix `lua scripts/swarm.lua self-test` on proved `dev`

## 4. Measure
- [ ] 4.1 Operator: go for one matched run, old against new (design section 5)
- [ ] 4.2 Run it, publish the numbers whatever they are

## Checks before merging into dev

At `af5db3b0`, the offline `swarm.lua` and `centilean.lua` self-tests and the
journal self-test and lint passed. Re-run them on the candidate after merging
current `dev` into this branch.

- Run `flutter analyze` and `flutter test`.
- Run `npm ci && node --test scripts/*.test.mjs`.
- Run `dart run scripts/export_problems.dart --no-lean` and verify that
  `assets/problems.json` is consistent. With Lean available, also run
  `lua scripts/check_proofs.lua --fast`, `lua scripts/check_proofs.lua --cheats`,
  and the Lean-backed export.
- After the export, run `node scripts/build-pages.mjs --check`.

The matched live run in section 4 requires the operator's go-ahead.
