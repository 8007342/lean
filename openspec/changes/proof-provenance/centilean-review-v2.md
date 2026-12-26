# Second Independent Review: CentiLEAN v2 (Theory, `Core.lean`, and Runtime)

- **Date:** 2026-12-26
- **Reviewer:** Antigravity (`macuahuitl/lean-5`, independent of the original author and first reviewer)
- **Audited baseline:** `dev@0b94bae` (cross-checked against `origin/work/4045-orch@d8a473d`)
- **Reviewed files:** `openspec/changes/proof-provenance/centilean.md`, `centilean-review.md`, `lean/CentiLean/Core.lean`, `lean/CentiColon/Core.lean`, `lean/Ledger/Core.lean`, `scripts/centilean.lua`, `scripts/swarm.lua`, `scripts/swarm.centilean.patch`, `scripts/journal.lua`, `openspec/changes/swarm-live-work/`.

## 0. Verdict

- **All three Lean formalizations compile cleanly with Lean 4.37.1** (0 warnings, 0 `sorry`, 0 `native_decide`, 0 custom axioms; standard axioms `propext`, `Classical.choice`, `Quot.sound` only):
  - `lean/CentiLean/Core.lean` (1670 lines): 87 theorems, 49 examples, 46 `#print axioms`.
  - `lean/CentiColon/Core.lean` (1726 lines): 108 theorems, 50 examples, 54 `#print axioms`.
  - `lean/Ledger/Core.lean` (1537 lines): 82 theorems, 30 examples, 25 `#print axioms`.
  - Counts match `site/centilean/index.html` and `site/centicolon/index.html`. (`centilean.md:4` still says `"Nothing is built."` although `scripts/centilean.lua` is built and wired into `scripts/swarm.lua`.)
- **F1–F6 closure status from `centilean-review.md`:** F3 (`dn` dropped), F5 (chance/cL dropped), and F6 (definitional theorems annotated) are closed. **F1 (budget/starvation), F2 (replanning/double-counting), and F4 (estimator interaction) are only partially closed**, and the v2 redesign plus Lua runtime introduced concrete new defects.
- **Top required fixes:**
  1. Repair `Core.lean` v2 model gaps (H1, H3, M1, M2, M4) before treating `Core.lean` as the specification of multi-goal swarm scheduling.
  2. Extend `openspec/changes/swarm-live-work/` to cover suspect isolation in `ranks()` (H2), budget-over-`needsPlan` precedence (H3), excluding `"dropped"`/`"sketched"` from `swarm.lua:history()` (H4), concurrency locks + un-hardcoding `publish()` (H5), and confirmation tactics/self-test hygiene (M3, M5, L1, L2).

## 1. High-Severity Findings

### H1. Model flattening breaks multi-goal / nested-plan reachability
- **Where:** `lean/CentiLean/Core.lean:1158-1235`; `scripts/centilean.lua:638-660`; `scripts/swarm.lua:127`.
- **Finding:** v2 replaced recursive `Tree` with a flat 2-level `Goal` (`plans : List (List Nat)`). The model cannot express nested sub-plans or shared lemmas across multiple goals, so it cannot express the `swarm-live-work` dead-goal scenario (`G = (A ∧ B) ∨ C`, `H = A ∧ D`, close `C`).
- Even for a single goal, `usedLive` (`Core.lean:1234-1235`) checks `planVal f p ≠ refuted`, which remains `true` for alternative `unknown` plans after another plan has already proved the goal. Thus `view.openLive` (`Core.lean:1371`) continues to report Plan 2's open lemmas as live after Plan 1 proves the goal.
- In runtime code, `centilean.lua:643-658` (`ranks`) repeats `planVal ~= "refuted"`, and `swarm.lua:127` assigns unranked non-held items rank `math.huge`, allowing provers onto unneeded work (the 41.8% token-waste mechanism in `swarm-1`).

### H2. Suspect lemmas do not hold sibling work in `swarm.lua`, violating `advise_work`
- **Where:** `lean/CentiLean/Core.lean:1539-1541`; `scripts/centilean.lua:277-288, 638-660`; `scripts/swarm.lua:116-127`.
- **Finding:** `Core.lean` (`advise_work`) guarantees a prover is paid only when `suspectsOf s = []`. In `centilean.lua:280`, `pick()` skips any goal with a suspect (`not M.suspectsOf(s)[1]`), leaving sibling lemma `B` of plan `[A, B]` (where `A` is `suspect`) unranked (`order[B] = nil`).
- However, `M.ranks()` (`centilean.lua:646-659`) marks only `A` as `held[A] = "suspect"`. Because `planVal([A, B]) = "unknown"`, `used[B]` stays `true` and `held[B]` is `nil`. `swarm.lua:127` then assigns `B` rank `math.huge` and dispatches provers to `B` while `A` is suspect.
- Additionally, `M.suspectsOf(run_of(v, G))` checks only depth-1 plans of `G`, never nested sub-plans, so a suspect inside a sub-plan of `A` does not pause sibling `B` even inside `pick()`.

### H3. `needsPlan` bypasses the budget check in `advise` / `adviseCore`
- **Where:** `lean/CentiLean/Core.lean:1525-1536, 1556-1558`; `scripts/centilean.lua:121-130, 270`.
- **Finding:** Both `Core.lean` (`advise`) and `centilean.lua` (`adviseCore`) test `goalStatus = .needsPlan` **before** `s.budget ≤ s.spent`. `Core.lean:1556` (`advise_writePlan`) codifies that `.writePlan` is returned regardless of budget, allowing unbounded cloud-planner spend after budget exhaustion.
- Meanwhile `centilean.lua:270` (`M.pick`) checks `if v.budget and v.budget <= v.spent then return {} end` first — an internal contradiction where `advise` says `write a plan` while `pick` reports budget exhaustion.

### H4. `swarm.lua:history()` counts `"dropped"` and `"sketched"` attempts toward caps and `after`
- **Where:** `scripts/swarm.lua:64-71, 118-127`.
- **Finding:** `history()` increments `mine[l]` and `all[l]` for every line in `attempts.jsonl`, regardless of `result`. Dropped attempts (stopped because the goal/lemma is no longer needed) and `"sketched"` outlines consume a worker's attempt allowance `w.attempts` and count toward `others < w.after`, directly contradicting `openspec/changes/swarm-live-work/specs/proof-swarm/spec.md` ("Dropped work is not a failure").

### H5. `swarm.lua` concurrency races and stale hardcoded `publish()`
- **Where:** `scripts/swarm.lua:110-132, 370-395, 505-525`.
- **Finding:**
  1. `choose()` has no job reservation: concurrent workers see `active(p, me) == 0` and duplicate work (already tracked in `swarm-live-work` task 2.3).
  2. `try_sketch` reads/updates `sketch/<key>.count` and appends to `subs.txt`, `sketches.txt`, and `attacks.tsv` without `flock`, risking clobbered sub-lemma IDs and interleaved lines.
  3. `publish()` (`swarm.lua:513-524`) hardcodes branch `work/0889-runs` (which `plan/resume.md` notes the mirror now refuses), hardcodes an old `Claude-Session` trailer, and omits the `Prover-Tool:` / `Prover-Model:` / `Arm:` trailers required by `AGENTS.md`.

## 2. Medium-Severity Findings

### M1. Missing `Run` invariants in `Core.lean`: `reg.Nodup`, `p ≠ []`, fresh-id facts
- **Where:** `lean/CentiLean/Core.lean:1132, 1238, 1298-1313`; `scripts/centilean.lua:56-62`.
- **Finding:** `planVal f [] = proved` allows an empty plan `[]` to prove any goal with zero lemmas, and neither `Goal` nor `Step.replan` forbids `p = []`. `Run` does not enforce `s.reg.Nodup` (comment only at line 1238); `Run.replan` appends `fresh` unconditionally (`s.reg ++ fresh`), so duplicate IDs double-count `closedWork`, `liveWork`, `idleWork`, `blunders`, and `failed`. Because `Facts` is a total function `Nat → Fact`, `Step.replan` can also register an ID whose `facts` is already `.closed`.

### M2. `fair` theorem does not cover dynamic estimators or replanning
- **Where:** `lean/CentiLean/Core.lean:1463`; `scripts/centilean.lua:234-247, 270-294`.
- **Finding:** `fair` assumes fixed `est` and fixed `ids`. In `centilean.lua:234-247`, `estimator(v)` uses the open-lemma count of the smallest living plan containing `i`. Closing one lemma in Plan A lowers `est` for its siblings; `replan` inserts fresh lemmas at `att = 0`. Both violate `fair`'s hypotheses and can starve older candidates unless waiting time is tracked across plans (tracked in `swarm-live-work` §4).

### M3. Global `attacks.tsv` path and incomplete Lean confirmation tactics
- **Where:** `scripts/centilean.lua:36, 159, 597, 606-617, 632`.
- **Finding:** `OWN = "lean/.lake/tmp-centilean"` is not updated by `M.configure()`, so `SWARM_TRY` trials share global `attacks.tsv` where an old `hit` overrides a later `survived` (`swarm-live-work` §3). Separately, `M.confirm_file` (`centilean.lua:597`) runs only `first | decide | norm_num | simp`, omitting `omega`, `grind`, and `aesop` — even though `centilean-review.md` §3.2 measured `grind` (9/26), `aesop` (9/26), and `omega` (2/26) as the main confirmation workhorses. `M.read_confirm` checks `#print axioms` without explicitly failing on `: error` lines.

### M4. Inconsistent `suspect` and orphan-attempt accounting
- **Where:** `lean/CentiLean/Core.lean:1372, 1517`; `scripts/centilean.lua:89, 297-325`.
- **Finding:** `view.suspects` counts all suspects in `reg` (including those only in refuted plans), whereas `suspectsOf` and `openLive` filter by `usedLive`, so `view.suspects > 0` can coincide with `advise = .work`.
- In `centilean.lua:297-325` (`M.recorded`), `r.failed` sums `v.attempts[id]` only over `id ∈ v.reg`, silently dropping orphan failed attempts while `r.spent` still sums their tokens. Live check on `swarm-1`: `223 failed attempts` with `lean/.lake/tmp-swarm` present vs `141 failed attempts` with `CENTILEAN_SWARM_TMP=/tmp/empty` (82 silently vanished; tokens unchanged at `2,546,707`).

### M5. `assemble_all` attribution and "proved" vs "kernel-checked" conflation
- **Where:** `scripts/swarm.lua:409-440`; `scripts/centilean.lua:206-214, 218`.
- **Finding:** `centilean.lua` reports a goal as `proved` as soon as all plan parts close, before `assemble_all` assembles and replays the whole proof (`swarm-live-work` §4). In addition, when `assemble_all` fails, it logs `result: "failed"` for `worker: "assembler"` against `parent`, which `centilean.lua:218` counts as a failed prover attempt against `parent`'s cap.

### M6. Refuter coverage and `split_file` fragility
- **Where:** `scripts/centilean.lua:515`.
- **Finding:** Numeric refutation currently enumerates only `ℕ`, `ℤ`, `ℚ`, `Fin n` (skipping `ℝ`, `Set`, `Finset`, `iSup`, `tsum` — 5 unsearched lemmas on `swarm-1`), and generator/attack cost is still omitted from `Run` and `swarm.lua`. `split_file` matches only literal `":= by\n  sorry\n"` and `"\ntheorem "`, missing `lemma`, inline `:= by sorry`, and 4-space indentation.

## 3. Low-Severity Findings

- **L1. Stale applied patch (`scripts/swarm.centilean.patch`):** `git apply --check --reverse scripts/swarm.centilean.patch` exits `0` — the patch is already applied to `scripts/swarm.lua` and should be removed.
- **L2. Failing `lua scripts/swarm.lua self-test` on `dev`:** fails at line 645 (`FAIL: lemmas are listed and hold one sorry`) because all 17 `swarm-1` lemmas are now proved on `dev`.
- **L3. Journal schema & doc drift:** `scripts/journal.lua` validates only `spans.jsonl` (not `attempts.jsonl`, `plans.jsonl`, or `lean.attack` spans from `centilean.md` §12); `centilean.md:4` still says `"Nothing is built."`
- **L4. Statement refutation after proved plan (`Core.lean`):** `Step.settle` permits `g.stmt` moving `.todo → .refuted` after a plan is `.proved`, flipping `goalStatus` from `.proved` to `.statementRefuted` (unsound unless Lean is inconsistent; document as an explicit consistency precondition).
