# Bottlenecks: what was slow, how we know, what we did

Night of 2026-12-22, one cloud agent (Claude) on macuahuitl. The method: solve known theorems, time every step, fix the largest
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
   - Try the slim agent `tools/agents/lean-prover.md`: copy it to `.claude/agents/` **before** a session starts; it cannot be added to
     a running one. Measure its "ready" first.
   - The local models have no such cost per call. Now that a check takes under a second, repeat their trial with outlines this fine.
2. **The outline.** With four writers the proving took 51 s. We did not time the outline; do that next. It is the part that nobody shares yet,
   and for new mathematics it is the hard part.
3. **The kernel replay in the full check**, about 2 min. A file costs 2.6 s more, because each one loads Mathlib again; the first costs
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

**Design, in order**

1. **One replay for all proofs.** `check_proofs.lua` calls `ReplayOnce` once for all of them. It uses the same kernel function as `leanchecker` and is
   stricter in one way: it also replays `Defs`, and builds on constants that the kernel has just checked. Before it may say `proved`: the whole
   cheat suite through it, the same verdicts as `leanchecker` on every proof, a cheat with the same name in two files, and a yes from the
   operator, because this is the part that we trust. Releases can keep `leanchecker` as a second opinion.
2. **The statement check in the same process** (38 s now, 20 loads of Mathlib). It would read the environment that was just replayed. Expected,
   not measured: the full check in about 15 s.
3. **Then no cache is needed** for replays. If the board grows to thousands of files: a cache keyed by the hash of the compiled file, its
   imports and the toolchain. `--changed` already does this per problem.
4. **The writer**, the real bottleneck of the other loop. More writers on finer lemmas (2.2 times faster for 2.7 times the tokens, one trial), and
   smaller edits instead of whole files. To see more, the trace needs spans for the writer: tokens, and time to the first check.

**Queue jobs:** in a queue job every Lean call asks for a container as large as the job's ceiling (19 GB), so several at once are refused
(`runtime_busy`). That was the unexplained failure of 2026-12-22. Give each call its own size:
`env TILLANDSIAS_LEAN_MEMORY_MIB=6000 CHECK_PARALLEL=3 lua scripts/check_proofs.lua`. The checker now also waits and tries again.

## How to measure

- **`lua scripts/bottleneck.lua`** ranks the last full check, call by call, and sums up the warm Lean and the search. `check_proofs.lua` writes one
  span per Lean call; `CHECK_TRACE=0` turns that off.

- Check with `lua scripts/warm_check.lua <run> <file>`; it labels the check. Run `lua scripts/warm_check.lua <run> start`
  **before** you start to think, or the first draft is not in the numbers.
- `lua scripts/lemma_clock.lua <run>` prints checks, failures, Lean time and the time between checks.
- `check_proofs.lua` prints the seconds of each stage. `/proc/pressure/memory` and `/proc/pressure/io` show thrashing.
- Tokens per agent are in the notice that Claude Code gives when an agent ends. Still missing: tokens in the trace, and spans for setup.
