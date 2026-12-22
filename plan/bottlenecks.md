# Bottlenecks: what was slow, how we know, what we did

Night of 2026-12-22, one cloud agent (Claude) on macuahuitl. The method: solve known theorems, time every step, fix the largest
share, measure again. **Three of our five guesses about a cause were wrong** (that Lean redoes unchanged text, that the
checker's walk is slow, that splitting the replay helps), and each measurement took minutes. So measure before you build.

## The run

Seven theorems, 38 lemmas and theorems with their parts, about 1,200 lines. The plan had guessed 3 days to 3 weeks for each of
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

## The next bottleneck

1. **Writing, 96 to 98 % of the time between checks.** Lean and search together are under 5 %. Making Lean faster gains almost
   nothing now. What can: several writers at once on independent lemmas (the outline first, then one writer each). That is the
   comparison gate 2 asks for, and it is worth doing now, because the shared parts can carry it.
2. **The kernel replay in the full check**, about 2 min for 16 problems. A file costs 2.6 s more, because each one loads
   Mathlib again; the first costs 4 s. Splitting it into more processes would be slower. One load for all files would need our own
   replay program, which is more to trust. Only releases pay this, so it can wait.
3. **Setup and surprises**, not in any trace: an old image, a library too new for it, a service container that vanished, queue
   jobs that fail without a log, a draft refused by the command check and sent again. Tonight they cost more than Lean did.

## How to measure

- Label checks `run/lemma` (`label` in `tools/lemma-finder/PROTOCOL.md`), and send one trivial check labelled `run/start`
  **before** you start to think, or the first draft is not in the numbers.
- `lua scripts/lemma_clock.lua <run>` prints checks, failures, Lean time and the time between checks.
- `check_proofs.lua` prints the seconds of each stage. `/proc/pressure/memory` and `/proc/pressure/io` show thrashing.
- Still missing: tokens per lemma, and spans for setup.
