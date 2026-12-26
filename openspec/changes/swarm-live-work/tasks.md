# Tasks

Owner of groups 1 to 3: Codex (`macuahuitl/lean-2`), `work/4044-swrm`. If no commit is there by the next session, a subagent of Claude takes them.
Claude reviews and merges.

## 1. The record
- [ ] 1.1 Copy the plan edges of swarm-1 from `lean/.lake/tmp-swarm` to `lean/journal/swarm-1/plans.jsonl` (first: the cache can vanish)
- [ ] 1.2 New runs write the same file; `view` reads it. Test: the same counts with and without the cache
- [ ] 1.3 `view` counts orphans on their own line

## 2. Live work
- [ ] 2.1 Reachability in `centilean.lua`; test the case G/H of design section 1, in all three states
- [ ] 2.2 `swarm.lua`: gate start, retry, running reply and step search; `dropped` costs neither cap nor budget
- [ ] 2.3 Reserve a job before it starts; test with two workers
- [ ] 2.4 Replay swarm-1 through the new rule and record the held share in `plan/bottlenecks.md`

## 3. Evidence and counting
- [ ] 3.1 `attacks.tsv` per run; test that an old hit does not hide a later result
- [ ] 3.2 `ready to assemble`, `assembled`, `kernel-checked` apart; waiting time per job

## 4. Measure
- [ ] 4.1 Operator: go for one matched run, old against new (design section 5)
- [ ] 4.2 Run it, publish the numbers whatever they are
