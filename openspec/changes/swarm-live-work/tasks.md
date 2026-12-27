# Tasks

Owner of groups 1 to 3: Codex (`macuahuitl/lean-2`), `work/4044-swrm`. If no commit is there by the next session, a subagent of Claude takes them.
Claude reviews and merges.

## 1. The record
- [x] 1.1 Copy the plan edges of swarm-1 from `lean/.lake/tmp-swarm` to `lean/journal/swarm-1/plans.jsonl` (first: the cache can vanish)
- [x] 1.2 New runs write the same file; `view` reads it. Test: the same counts with and without the cache
- [x] 1.3 `view` counts orphans on their own line

## 2. Live work
- [ ] 2.1 Reachability in `centilean.lua`; test the case G/H of design section 1, in all three states
- [ ] 2.2 `swarm.lua`: gate start, retry, running reply and step search; `dropped`, `sketched`, and `assembler` lines excluded from `history()` so they cost neither cap nor `after` nor budget
- [ ] 2.3 Reserve a job before it starts and wrap `try_sketch` shared files in `flock`; test with two workers
- [ ] 2.4 Replay swarm-1 through the new rule and record the held share in `plan/bottlenecks.md`
- [ ] 2.5 Hold sibling lemmas in `ranks()` when any lemma in a viable plan (or nested sub-plan) is `suspect`; test `[A, B]` with `A` suspect
- [ ] 2.6 Check `budget <= spent` before `needsPlan` in `adviseCore` (and align `Core.lean`); test exhausted budget with all plans refuted

## 3. Evidence and counting
- [ ] 3.1 `attacks.tsv` per run; test that an old hit does not hide a later result
- [ ] 3.2 `ready to assemble`, `assembled`, `kernel-checked` apart; waiting time per job
- [ ] 3.3 Add `omega`, `grind`, and `aesop` to `centilean.lua:confirm_file` and check for `: error` in `read_confirm`
- [ ] 3.4 Un-hardcode `swarm.lua:publish()` (remove `work/0889-runs` and old session trailer; emit `Prover-Tool:` / `Prover-Model:` / `Arm:`), remove already-applied `scripts/swarm.centilean.patch`, and fix `lua scripts/swarm.lua self-test` on proved `dev`

## 4. Measure
- [ ] 4.1 Operator: go for one matched run, old against new (design section 5)
- [ ] 4.2 Run it, publish the numbers whatever they are
