# Bottlenecks: what was slow, how we know, what we did

Night of 2026-12-22, one cloud agent (Claude) on our workstation. The method: solve known theorems, time every step, fix the largest
share, measure again. **Three of our five guesses about a cause were wrong** (that Lean redoes unchanged text, that the
checker's walk is slow, that splitting the replay helps), and each measurement took minutes. So measure before you build.

## The run

Seven theorems, 38 lemmas and theorems with their parts, about 1,200 lines, and Liouville after them. The plan had guessed 3 days to 3 weeks for each of
the six that it lists (Mertens 2 is an extra).

| Theorem | Lemmas | Checks | Failed | Lean time | First to last check |
|---|---|---|---|---|---|
| Sobolev, L⁶ in space | 1 | 2 | 1 | 1.2 s | not marked |
| Mertens 1 | 7 | 7 | 2 | 2.4 s | not marked |
| Loomis–Whitney | 2 | 2 | 1 | 1.5 s | 86 s, with Pólya–Vinogradov |
| Pólya–Vinogradov | 7 | 5 | 1 | 2.4 s | 87 s, with Loomis–Whitney |
| Mertens 2 | 3 | 3 | 0 | 4.5 s | 65 s |
| Smooth extension, Borel's lemma | 6 | 7 | 3 | 3.5 s | marked too late |
| Zeros of zeta near a height | 12 | 5 | 0 | 3.2 s | 106 s |
| Liouville in n dimensions (after the first release) | 15 | 12 | 7 | 18.5 s | 150 s |

A failed check of a file that only imports a broken one counts too. The theorems are known and the model has surely seen proofs of
them, so this says how fast the **forge** is, not how hard new mathematics is. Tokens are not in the telemetry: gate 2 of the
Millennium plan still lacks its cost numbers and the comparison of roles with one agent.

## What was slow, in the order we met it

| Step | Before | After | Cause | Fix |
|---|---|---|---|---|
| Warm check of a real file | 2.7 s | 0.1 to 0.8 s, the first of a large file 2 s | Checks went to any free Lean, so files pushed each other out of memory. Not the import, as guessed: Lean already reuses the unchanged start of a text (0.09 s for 844 lines) | `serve.rs`: a check goes to the free Lean whose last text starts most like it |
| Statement and axiom check | 208 s for 13 | 32 s for 16 | Mathlib was loaded twice in one process. The second load took 4.8 s against 0.7 s; it cannot use Mathlib's fixed address, so it is a private copy. Several at once ran under memory and disk pressure, about 48 s each instead of 11 s alone. Not the slow walk, as guessed: compiling it gained little | `CheckProof.lean` reads the statement's own small file |
| Checking one new proof | the whole suite, 5 min 28 s | 35 s for two new ones | Everything was replayed each time | `check_proofs.lua --changed`, for work in progress only |
| Search | refused "Sobolev" though Mathlib has it | the right lemma is lead 1 and 3 | The floor hides true hits just below it | A refusal now carries the `nearest` five |
| Telemetry | 306 garbled lines | none new | One line went out in many writes | One write per line |

The new statement check also closed a **hole**: a proof could use a definition of the same name from another `Defs` file. The cheat
`OtherDefinition` passed the old checker and fails the new one. None of our proofs did this.

## Several writers or one?

After those fixes, 93 to 98 % of the time between checks was writing. So we tried several writers at once, on a zero-free region of zeta:
one outline with four gaps, the same model, the same tools, the same mathematical hints. Arm B began after arm A had ended and did not see
its proofs.

| | Four agents, one gap each | One agent, all four |
|---|---|---|
| Proved | 4 of 4 | 4 of 4 |
| Time | **51 s** (the longest; 135 s together) | 114 s |
| Tokens | 187,333 | **69,471** |
| Proof | 334 lines | 344 lines |

2.2 times faster for 2.7 times the tokens. This is **one trial** of an easy, known theorem, with good hints: a first number, not a law. The
time to write the outline is in neither column. Waiting for a free Lean was 0.0 s, so two warm Leans are enough for four writers.

**Why it costs more:** an agent that only answers "ready" uses 30,837 tokens. Four of those are 123,000 of the 187,000. Without them the
arms are 64,000 and 39,000. A built-in agent with four tools still uses 24,719, so fewer tools save about a fifth.

## The next bottleneck

1. **What an agent costs before it works: about 31,000 tokens.** One small lemma is about 10,000 to 16,000 tokens of work, so a swarm with one lemma
   per agent spends most of its budget on arriving. To do:
   - Give each agent a **bundle** of lemmas that belong together, enough that the work outweighs the start. By the numbers above
     (an estimate, not a measurement) two agents with two lemmas each would need about 110,000 tokens.
   - Try the slim agent `.claude/agents/lean-prover.md`. It is in git, so every session started after 2026-12-23 has it.
     Measure its "ready" first.
   - The local models have no such cost per call. Now that a check takes under a second, repeat their trial with outlines this fine.
2. **The outline.** With four writers the proving took 51 s. We did not time the outline; do that next. It is the part that nobody shares yet,
   and for new mathematics it is the hard part.
3. **The kernel replay in the full check** (solved for daily work, see below), about 2 min. A file costs 2.6 s more, because each one loads Mathlib again; the first costs
   4 s, so more processes would be slower. Only releases pay this.
4. **Setup and surprises**, not in any trace: an old image, a program built for a newer system library, a service container that vanished, queue
   jobs that fail without a log, a draft refused by the command check and sent again. Tonight they cost more than Lean did.

## Measured on 2026-12-22, after the warm Mathlib

**Is Lean the bottleneck? Not while proofs are written. In the full check yes, but for loading Mathlib, not for the mathematics.**

| Loop | Time | Where it goes |
|---|---|---|
| Writing proofs (five runs of last night, 528 s from first to last check) | Lean 42 s, 8 % | The other 92 % is the writer: reading, thinking, writing. Waiting for a free Lean: 0 s. A search: 24 ms |
| Full check of 20 proofs (one timed run) | 194 s | kernel replay 153 s, statements and axioms 38 s, build 3 s |

The replay costs about 3 s **per file** (309 s for 94 files, two at once on average), whatever is in the file: `leanchecker` imports Mathlib again for each. So
splitting a proof into more files makes the full check slower. The same replay on one loaded Mathlib (`lean/ReplayOnce.lean`, two runs):

| | `leanchecker` | One Mathlib |
|---|---|---|
| All 20 proofs | 153 s | **6 s**: 1.9 s loading, 2.1 s replay on 20 threads, the rest is starting |
| The largest, Erdős 835 (13 files) | 36.8 s | 2.0 to 2.1 s, half of it one lemma, `CoreK6Type33` |
| The cheat `SkipKernel` | rejected | rejected |

**Two stages (approved by the operator and built, 2026-12-22)**

| Stage | Command | Verdict | Time for 20 proofs, one run each |
|---|---|---|---|
| Predict | `scripts/warm_check.lua`, while writing | none | 0.1 to 3 s per file |
| Execute | `check_proofs.lua --fast` | `replayed`: good enough to build on and to merge into `dev` | 22.5 s when everything is new (statements 10 s, replay and receipt 9 s, build 4 s); **3.1 s** when nothing changed |
| Retire | `check_proofs.lua`, in the background | `kernel-checked`, the only source of "proved" | 188 s (`leanchecker` 145 s, statements 32 s, the fast replay for comparison 9 s, build 3 s) |

- **Receipts.** The replay writes down every declaration that the kernel holds afterwards. `lean/CheckReceipts.lean`, which shares no code with it,
  reads the compiled files and compares: 774 lines for the 20 proofs (shared files count once per proof), 772 accepted and 2 skipped. The two are
  helpers that Lean's compiler made in Erdős 835 (`Cert.ctorIdx._impl`, `check._unsafe_rec`); `leanchecker` skips them too, by the same rule.
- **Fingerprints.** A stored `replayed` is used again only if every compiled file of ours behind the proof and the statement, the tools and the pinned
  versions are the same. Mathlib's own compiled files are not hashed.
- **Comparison.** Every full run, and `--cheats`, makes the fast replay too. One disagreement makes it fail, and no report is written. The count is
  in `scripts/bottleneck.lua`. So far 24 verdicts compared, none differ. That is an alarm, not a proof.
- **A trap we found.** Two files may hold a theorem of the same name and type, and Lean's `replay` does not look at the second proof. Lean makes such
  pairs by itself (`exch.eq_1` in Erdős 835), so they cannot be refused. The second one now goes to the kernel under a name of its own. The new cheat
  `SameName` has a false second proof, and both replays reject it.
- **When to run the full check:** once per merged batch, before every release, and after a change of the checker, Lean or Mathlib.
- A fast run writes only below `lean/.lake/replay/`, never `lean/check-report.json`, and the exporter knows only `kernel-checked` as proved.

**Next**

1. **Done: the statement check on one Mathlib** (`lean/CheckStatements.lean`), 30 s to 10 s. `CheckProof.lean` still decides `kernel-checked`, and every
   full run compares the two: 33 verdicts, 0 disagreements. Left: three processes load Mathlib once each in a fast run.
2. **`--fast` is not incremental inside a proof:** a changed file means that all files of that proof are replayed. At 0.2 to 1.7 s per proof that is fine.
3. **The writer**, the real bottleneck of the other loop. More writers on finer lemmas (2.2 times faster for 2.7 times the tokens, one trial), and
   smaller edits instead of whole files. To see more, the trace needs spans for the writer: tokens, and time to the first check.

**Queue jobs:** in a queue job every Lean call asks for a container as large as the job's ceiling (19 GB), so several at once are refused
(`runtime_busy`). That was the unexplained failure of 2026-12-22. Give each call its own size:
`env TILLANDSIAS_LEAN_MEMORY_MIB=6000 CHECK_PARALLEL=3 lua scripts/check_proofs.lua`. The checker now also waits and tries again.

## The loop: every iteration removes one bottleneck

1. **Measure:** `lua scripts/writer_clock.lua --save`, then `lua scripts/bottleneck.lua`.
2. **Pick** the largest share. Write down the expected gain **before** building anything.
3. **Change one thing.** Measure again on the same work.
4. **Keep it only if the gain is there** and no verdict changed. Otherwise take it out and say so in the table.
5. **Record it** in the table below, failures too.

| Date | Bottleneck | Change | Before | After | Kept |
|---|---|---|---|---|---|
| 2026-12-22 | Lean started again for each check | Warm Lean | 3.1 s | 0.1 s (medians, 55 files) | yes |
| 2026-12-22 | The replay loads Mathlib for each file | One replay for all (`--fast`; `leanchecker` still decides `proved`) | 153 s | 8 s, with receipts | yes |
| 2026-12-22 | Unchanged proofs checked again | Fingerprints (`--fast`) | 41.6 s | 3.1 s | yes |
| 2026-12-22 | The statement check loads Mathlib for each proof | One check for all (`--fast`) | 30 s | 10 s; a fast run with everything new 41.6 to 22.5 s | yes |
| 2026-12-22 | The right lemma is found but not first | A warm Lean tries the 50 nearest on the goal | first in 21 of 32 | 26 of 32 (a best case), median 0.6 s | yes |
| 2026-12-23 | Writing: names that Mathlib has renamed | The checker lists the nearest names and keeps the goal of a long message | 2 problems, 183 s (mean of two runs each) | 133 s, one run each; the suggestion was used in 1 of the 2 | yes, but the size of the gain is not known |
| 2026-12-23 | Writing | UltraRanker and `goal` offered to the writer | 4 problems, 238 s | 234 s: **nobody who had it searched**. Predicted: 20 % less | the tool stays, no gain here |
| 2026-12-23 | Writing | Told to search for every key step first | 2 problems, 149 s | 168 s. Predicted: 15 % less | no |
| 2026-12-23 | Search quality | Lean Finder as a second layer, on the processor | 61.3 % in the top 10, 72 of 891 wrongly refused | 72.2 %, 42 refused; a new question 0.03 to 0.8 s | yes |
| 2026-12-23 | Candidates for Lean as a judge | Take them from both layers in turns | right lemma first in 26 of 32 | 26 of 32 | yes, it costs nothing more |
| 2026-12-22 | Search quality | Mix word search into the vectors | 70.0 % in the top 10 | 70.3 % at best, fewer first places | no |
| 2026-12-23 | What an agent costs before it works | The slim agent `lean-prover` (four tools, a short brief) | 30,837 tokens to say "ready" | **7,879**. Predicted: about 20,000 | yes |
| 2026-12-23 | Tokens per proof, several writers | Two slim agents with two lemmas each, same outline and hints as the four-agent arm | 187,333 tokens, 51 s (four general agents) | **74,253**, 78 s. Predicted: 57,000 | yes |
| 2026-12-23 | Tokens per proof, one writer | One slim agent, all four lemmas | 69,471 tokens, 114 s | **48,464**, 118 s. Predicted: 47,000 | yes |
| 2026-12-23 | Judging fidelity, local model (`scripts/judge.lua`) | Qwen4-35B-A3B without its thinking phase (`JUDGE_THINK=0`) | 52 s an item; 5 of 9 judged right | **14 s**; on all 39: 23 of 24 caught, 4 of 15 false alarms | yes, but it alarms too often |
| 2026-12-23 | Judging fidelity, two model judges | Both at once on the one GPU | 14 s an item, one judge | 30 s an item each: no gain | no; run them in turn |
| 2026-12-23 | Refuter misses (CentiLEAN) | 120 instances instead of 24 | 3 of 24 caught, 12 s | 4 of 24, 68 s; most small instances fail the hypotheses (`Prime 0`) | an option (`REFUTE_LIMIT`); next: instances where the hypotheses hold |
| 2026-12-24 | CriticLean-14B on the host GPU | Context 8,192 instead of 32,768 (the KV cache had pushed layers to the processor) | 7 tokens/s | **19 tokens/s**, about 35 s an item | yes |

**Open, largest first**

- **The warm Lean serves stale imports after a dependency is rebuilt** (found 2026-12-24). After an edit to
  `FermatEra/Library/Books.lean` and `lake build`, `lua scripts/fidelity.lua` still got "Imports are out of date" and an unknown
  name, in 0.0 s, from the warm Lean; `services.stop` and `services.ensure` for `lean-search` cleared it. A warm check after a
  rebuilt import must reload, or report itself stale and fall back to a cold Lean.

- **What comes after the proof.** De la Vallée-Poussin's region: the proof took 1.5 minutes with three agents, and the commit came 9 minutes after they started.
  The rest was the full check and the cheats (4.5 minutes, 168 s of it `leanchecker`), the texts for the page, and two faults in the page builder.
- **The writer, while proving:** see the next section. Its time is the length of the proof, so shorter proofs and more hands are what is left.
- **Search time:** several questions in one command run one after the other, 0.8 s each: 8 s for eleven. Asking them together would save most of it.
  A new question now waits 0.8 s for the second layer (`second.wait_us`). Little beside a writer's minutes; if a proof run shows otherwise, keep
  the shared start of the questions in memory, or answer with the first layer and send the second after it.
- **Search quality:** two embedders and Lean as a judge are built (`plan/mathlib-access.md`, trial 5). Whether they help is for the next proof run to show.

## Blind runs (2026-12-23): the first look inside the writer

Solved problems were proved again by agents that saw only the statement (`tools/blind-test/`). All 14 proofs passed: same statement, three axioms,
and no transcript opens the project. Then two new theorems, in the same evening.

| Problem | One layer | UltraRanker | New checker | New checker, search first |
|---|---|---|---|---|
| Sobolev, L⁶ | 28 s | 24 s | | |
| Loomis–Whitney | 28 s | 26 s | | |
| Mertens 1 | 50 s | 58 s | 36 s | |
| Liouville in n dimensions | 132 s | 126 s | 97 s | |
| Pólya–Vinogradov | | | 50 s | 58 s |
| Zeros of zeta near a height | | | 99 s | 110 s |

New: Mertens 3 in 35 s (one agent), and de la Vallée-Poussin's zero-free region in 93 s (three agents, 250 s of work together, after an outline of about a minute).

- **Where the time goes** (the first 12 runs, 758 s): writing 61 %, thinking 29 %, Lean 10 %, search 0 %. A run needs 1 to 5 checks.
- **The model writes about 125 tokens a second whatever it does, so time is the length of the proof.** That is why three agents on three parts took 93 s
  instead of 250 s.
- **Search is not the bottleneck on known mathematics.** The model knows these lemmas by name and uses `grep` for the details. What it does not know is what was
  renamed since. So the help belongs in the checker's answer, where nobody has to ask for it.
- **What this does not show:** one run per cell. The four pairs in which nobody used the new tool differ by 5 to 17 %, and four pairs are too few to say how large chance differences can be. All these theorems are in textbooks, and the model may know
  proofs of them. On mathematics that nobody has written down, search and outlines may matter far more. That is the next thing to test.

## How to measure

- **`lua scripts/writer_clock.lua`** splits a writer's time from Claude Code's transcripts and counts the kinds of messages in Lean's answers.
  **Run it with `--save` before a restart:** the forge does not keep transcripts. It stores counts, times and the names of checked files only.
  Its first use, on three agents that built tools and proved nothing: thinking 21 %, writing 23 %, Lean 19 %, other commands 37 %.
  The message counts are rough: a command that only prints such words counts too.

- **`lua scripts/bottleneck.lua`** ranks the last full check, call by call, and sums up the warm Lean and the search. `check_proofs.lua` writes one
  span per Lean call; `CHECK_TRACE=0` turns that off.

- Check with `lua scripts/warm_check.lua <run> <file>`; it labels the check. Run `lua scripts/warm_check.lua <run> start`
  **before** you start to think, or the first draft is not in the numbers.
- `lua scripts/lemma_clock.lua <run>` prints checks, failures, Lean time and the time between checks.
- `check_proofs.lua` prints the seconds of each stage. `/proc/pressure/memory` and `/proc/pressure/io` show thrashing.
- Tokens per agent are in the notice that Claude Code gives when an agent ends. Still missing: tokens in the trace, and spans for setup.

## Slim agents (2026-12-23, after the restart)

The same blind trial as "Several writers or one?": the four gaps of the ninth-power zero-free region, the outline of `1612c17`, the same hints,
folders in `~/.cache/tillandsias-project/blind/ZeroFree-c` and `-d`. No transcript opened a project proof. Both arms check "ok" with the
statement unchanged.

| | Two slim agents, two lemmas each | One slim agent, all four | Before: four general agents | Before: one general agent |
|---|---|---|---|---|
| Tokens | 74,253 | 48,464 | 187,333 | 69,471 |
| Time | 78 s (the longer one) | 118 s | 51 s | 114 s |
| Checks | 2 + 12 | 10 | | |

- **Arriving got four times cheaper** (30,837 to 7,879). Now the work is the larger share: two agents cost 1.5 times one, not 2.7 times.
- **Splitting by file order costs waiting.** In arm C the second agent needed a lemma of the first, waited, and checked against a stub it wrote
  itself. Give each agent lemmas whose statements are fixed in the outline, and tell it not to wait: the enstrophy run below did so and nobody waited.
- **A first new problem with slim agents:** enstrophy in the plane (`ns-enstrophy-plane`), an outline of eight gaps written by the main session,
  proved by two slim agents at once: 40,799 and 58,927 tokens, 65 s and 90 s, 8 checks, 372 lines. Time to write the outline was not measured:
  it is still the missing number (point 2 of "The next bottleneck").
- One trial each, on known mathematics. Not a law.
- **Fermat's right-triangle theorem** (`fermat-right-triangle`), the same way: statement locked, four gaps, two slim agents at once. 23,979 tokens and 59 s
  (three lemmas), 35,747 tokens and 119 s (the even descent). Every lemma passed its first check; 193 lines. Fermat's proof is in textbooks,
  and Mathlib's `Four.lean` was a close model.

## The swarm kept working on questions that were already answered (2026-12-26)

Found by Codex, recounted by Claude from `lean/journal/swarm-1/attempts.jsonl` with the same result.

- `Erdos269Infinite/TailLcmOne` was proved on 20 December at 23:30:19 UTC. After that the swarm started 80 attempts on parts of an older plan
  for the same lemma: 79 failed, one made a sketch. They hold **1,064,025 of the run's 2,546,707 recorded tokens (41.8%)**. These were tokens of
  local models: time on this computer, not money. Not all of it would have been saved: a stopped worker would have taken other work.
- **Part of the record is only in a cache.** `lua scripts/centilean.lua view` counts 223 failed attempts with the sketches in
  `lean/.lake/tmp-swarm`, and 141 without them. No page of the site shows either number.
- **Next** (Codex, `work/4044-swrm`): write the plan's edges to the journal; stop work that no open question needs any more; keep the evidence of
  each run apart. A new run of the swarm to measure the gain waits for the operator.

## Replay of the swarm reachability rule

Replayed the start of each archived attempt using its finish time less its
recorded duration. Followed the recorded plan edges in
`lean/journal/swarm-1/plans.jsonl` to find the roots that needed each gap.
The replay counts an attempt only if it started strictly after every
consuming root was proved. It holds 80 attempts, all under TailLcmOne,
with 1,064,025 of 2,546,707 recorded completion tokens (41.8%). Every
recorded successful attempt remains. The archive lacks timestamps for
plan drops and mid-call cancellation, so this measures work exposed
after root closure. It does not estimate the tokens a newly available
worker would spend elsewhere.
