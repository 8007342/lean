# Design: a CentiColon-style grade for Lean proof progress

Status: proposal, 2026-12-20. Nothing in Part 2 is built. Part of the `proof-provenance` change;
sibling files are `journal.md` (what is recorded) and `website.md` (what a visitor sees). It
extends `openspec/changes/lean-local-experts-runtime/design.md` ("the runtime design"): D1 to D6
and sections 14 and 15.

Two questions are answered here:

1. Can the CentiColon score itself be trusted? (Part 1, checked with Lean.)
2. How should progress on a Lean proof be graded while it is being developed? (Part 2.)

## 0. Summary

| # | Finding or decision | Basis |
|---|---|---|
| F1 | Over unbounded integers, with one line per id, the scorer is sound: earned never exceeds the denominator, earned + residual = denominator, and raising a state never lowers the score. | Proved in the model |
| F2 | In the binary's 64-bit arithmetic every one of those properties fails once the weights total 2^64 or more. Realistic weights (hundreds per obligation) never get there, and below 2^64 the binary's arithmetic is exact. | Proved in the model; measured on the binary |
| F3 | A repeated id keeps the **last weight** and **any pass**. So a failure disappears behind a pass, the result depends on line order, and appending a *failing* line can raise both earned and the percentage. | Measured; reproduced in the model |
| F4 | "100 %" does not mean "every obligation passes". A weight of 0 hides a failure, and empty input is 0 of 0. | Proved in the model; measured |
| F5 | `regime` is not "Broken whenever the denominator changes". Adding an obligation, deleting one, or changing a weight changes the denominator and the regime stays `monotone`. | Proved in the model; measured |
| F6 | The eight evidence credits the maintainer reported add up to **1.10**, not 1.00. A requirement reaches full marks with 0.10 of evidence missing, and the first 10 % of a penalty costs nothing. | Found by Lean on the reported numbers |
| F7 | An unknown status word (`maybe`, `PASS`, `passed`) is scored as a failure with exit code 0. The maintainer's report says such input exits 2 unscored. | Measured |
| D1 | For Lean, grade **obligations that a script can check**, in two lanes that are never added together: the statement and the proof. | Proposal |
| D2 | A theorem's proof lane has a **fixed budget**. A split divides a lemma's budget among its pieces and earns nothing by itself. Only lemmas whose whole subtree is `sorry`-free earn. | Proposal; the invariance is proved in the model |
| D3 | The regime is computed from **two consecutive ledgers**, so any change of ids or weights is flagged, not only tombstones. | Proposal, from F5 |
| D4 | The headline is not a percentage. It is the existing binary verdict plus counts. The cc value is a detail, and it is labelled conditional on the plan. | Proposal |

Acceptance is unchanged: a problem is proved when `scripts/check_proofs.lua` says
`kernel-checked`, and at no other time. No grade in this file feeds that decision.

## 1. How to read this

- **Measured**: I ran it on 2026-12-20 in this forge. The binary is `tillandsias-plan
  0.1.0+bbd96ecfa01bdfbb`, SHA-256 `c66ce874ed2d010fe5d57712393ce00c02a48d38d3a0c0e28b2097563488abc8`.
- **Proved in the model**: a theorem in Appendix A, compiled by Lean 4.37.1. It is a statement
  about the model. It says something about the binary only as far as the model matches the
  binary (section 5).
- **Reported by the maintainer**: facts about the Tillandsias source relayed to me on
  2026-12-20, cited to `methodology/proximity.yaml`, `methodology/math-foundations.yaml` and
  `crates/tillandsias-plan/src/obligation.rs` on `linux-next`. I have not seen those files.
- **Read from the binary**: I disassembled the scoring routine. This is weaker than reading
  source and is marked where used.
- **Inferred**: my own reasoning. **Proposal**: a design choice for the operator.

Read in this repository: `CLAUDE.md`, the runtime design (sections 4, 14, 15),
`scripts/check_proofs.lua`, `lean/CheckProof.lean`, and the two skills
`/opt/skills/coordinate-multihost-work/SKILL.md` and
`/opt/skills/merge-to-main-and-release/SKILL.md`.

## 2. What a CentiColon is

- **Unit (reported).** 1 cc is 1/100 of a normalised spec-obligation closure point. It measures
  auditable obligation closure, "not confidence, effort, or proof of correctness".
- **Use (read in the skills).** Residual debt is `R = N_CentiColons + N_UnimplementedSpecs +
  N_OpenIssues`, with a convergence velocity over time. The release grade is the headline: a
  failing litmus test un-earns its requirements, and a metric that cannot be observed is recorded
  as a gap, never as zero.
- **Two layers (reported).**
  - The *scorer* (`centicolon_function`): integer sums over a ledger of obligations. Section 3.
  - The *evidence rollup*: weights, multipliers, fractional credits, caps and penalties.
    Section 6.
- **Monotonicity claim (reported).** Monotone only for transitions that keep obligation ids and
  add no penalties, ambiguity or denominator changes.
- **Known weaknesses the maintainer lists (reported).** A pass earns full weight but shows only
  `PositivelyTested`; requirement identity across edits rests on the author; asserts that cannot
  fail; deleting requirements; rewording titles; documentation volume can inflate the score; a
  skipped gate may count as pass (unconfirmed). No recorded case of the score rising while
  correctness fell.

## 3. The scorer as observed

`tillandsias-plan score-checks` reads `<check-id> <weight> <pass|fail>` lines and prints
`{earned, denominator, residual, regime}`.

### 3.1 Rules

| Rule | Basis |
|---|---|
| `denominator` = sum of the weights of obligations that are not tombstoned | Reported; read from the binary; consistent with every probe |
| `earned` = sum of the weights of live obligations whose state is at least `earned_at`. States are the chain Absent < Declared < Traced < PositivelyTested < NegativelyTested < RuntimeObserved < EvidenceBundled. In `score-checks`, `pass` sets PositivelyTested, which is `earned_at` | Reported |
| Both sums are `u64` and **wrap** on overflow | Measured |
| `residual` = denominator minus earned, saturating at 0 | Reported; measured |
| `regime` is `monotone`, or Broken ("denominator scope changed: an obligation was tombstoned") when anything is tombstoned | Reported; the string is in the binary |
| A repeated id is one obligation: the last weight wins, and the state is the highest seen | Measured; inferred to be a map insert plus a join on the state |
| Only the exact word `pass` earns. Every other third word is a failure, exit code 0 | Measured |
| A line with the wrong number of fields, or a weight that is not a decimal `u64`, refuses the whole input: exit code 2, nothing printed on stdout | Measured |
| Blank lines are skipped. `+1` and `01` are accepted as 1. `1e2`, `0x10`, `1_000`, `-1`, `0.5` and 2^64 are refused. `#` does not start a comment | Measured |
| `percent_closed` = earned / total × 100 as a float, and 0 when the total is 0 | Reported. `score-checks` does not print it |

### 3.2 Probes (measured)

`M` is 18446744073709551615 (2^64 − 1) and `H` is 9223372036854775808 (2^63).

| Input lines | earned | denominator | residual |
|---|---|---|---|
| (empty) | 0 | 0 | 0 |
| `a 1 pass`, `b 1 fail` | 1 | 2 | 1 |
| `a 1 pass`, `a 1 fail` | 1 | 1 | 0 |
| `a 1 fail`, `a 1 pass` | 1 | 1 | 0 |
| `a 1 pass`, `a 5 fail` | 5 | 5 | 0 |
| `a 5 fail`, `a 1 pass` | 1 | 1 | 0 |
| `a 1 fail`, `a 5 fail` | 0 | 5 | 5 |
| `a 1 pass`, `b 2 fail`, `a 4 fail` | 4 | 6 | 2 |
| `a 1 pass`, `b 1 fail`, `b 0 fail` | 1 | 1 | 0 |
| `a 1 pass`, `b 0 fail` | 1 | 1 | 0 |
| `a 1 maybe` (also `PASS`, `Pass`, `passed`, `skip`, `tombstone`) | 0 | 1 | 1 |
| `a M pass` | M | M | 0 |
| `a M pass`, `b 1 pass` | 0 | 0 | 0 |
| `a M pass`, `b 1 fail` | M | 0 | 0 |
| `a M fail`, `b 1 fail` | 0 | 0 | 0 |
| `a M fail`, `b 2 pass` | 2 | 1 | 0 |
| `a H pass`, `b H fail` | H | 0 | 0 |
| `a H pass`, `b H pass` | 0 | 0 | 0 |
| `a 1 pass`, `b 3 fail` | 1 | 4 | 3 |
| `a 1 pass`, `b 3 fail`, `c 18446744073709551613 fail` | 1 | 1 | 0 |

Every row printed `"regime":"monotone"`.

### 3.3 Tombstones

I found no way to tombstone an obligation through `score-checks`. Status words (`tombstone`,
`tombstoned`, `retired`, `waived`, `removed` and others), id prefixes (`-`, `~`, `!`,
`tombstone:`), a weight of 0 and command-line flags all left the regime `monotone`. **Read from
the binary:** the scoring routine takes a set of tombstoned ids, skips them in both sums and
returns the Broken text when it meets one. So tombstones exist in the library and, as far as I
could find, not on this command's input. Every tombstone result below is therefore about the
model and the maintainer's description, and is **not measured**.

### 3.4 Where measurement and report disagree

| Report | Measured |
|---|---|
| "Only pass and fail exist, and malformed input exits 2 unscored" | `b 1 maybe` exits 0 and counts as unearned. Only structural errors exit 2 |
| "Broken whenever the denominator changes" (suggested theorem) | The regime is a property of one ledger, not of a change. See P6 |

The first is safe in direction (an unknown word lowers the score) but a typo such as `Pass`
silently un-earns a requirement.

## 4. The model, and what Lean says

Appendix A holds the Lean source. It has four parts: the ledger over unbounded naturals; the
same sums modulo 2^64; the fold from input lines to the ledger, with the duplicate rule; and the
evidence rollup.

Percentages are compared by cross-multiplication, so no theorem divides by zero.

| | Property | Exact arithmetic, one line per id | 64-bit | Duplicate ids | Empty input | Tombstones (model only) |
|---|---|---|---|---|---|---|
| P1 | earned ≤ denominator | **Proved** `earned_le_den` | **Fails** `earned_gt_den_64`: earned 2^63, denominator 0 | Holds (it is a property of the folded ledger) | 0 ≤ 0 | Holds |
| P2 | earned + residual = denominator | **Proved** `earned_add_residual` | **Fails** `sum_identity_fails_64` | Holds | Holds | Holds |
| P3 | Fixing one check never lowers the score | **Proved** `earned_upgrade`, `fix_never_lowers`: earned does not drop, the denominator and the regime are unchanged | **Fails** `fix_lowers_64`: earned goes from 2^63 to 0 | Not proved either way for "change one line from fail to pass". But appending a *failing* line raises earned from 1 to 5: `failing_line_raises_earned` | Nothing to fix | Proved only for changes that keep every tombstone |
| P4 | Adding an obligation never raises the percentage unless it passes | **Proved** for a new id: `add_unearned_not_higher`. And a passing one never lowers it: `add_earned_not_lower` | **Fails** `failing_obligation_raises_percentage_64`: 1 of 4 becomes 1 of 1 | **Fails** `failing_line_raises_percentage`: 1 of 2 becomes 1 of 1 | From 0 of 0, a failing obligation gives 0 of w | Not applicable |
| P5 | 100 % exactly when every obligation passes | **Refuted as stated.** True version, `full_iff`: earned = denominator exactly when every obligation is tombstoned, or earns, or has weight 0. `full_with_a_failure` is 100 % with a failing weight-0 obligation | **Fails** `all_fail_no_residual_64`: everything fails and earned = denominator = residual = 0 | **Fails** `duplicate_hides_failure` | All obligations pass (there are none) and the grade is 0 %, by the reported convention | A tombstoned failure is excluded; the regime says so |
| P6 | Regime is Broken exactly when the denominator changed | **Refuted in both directions.** `denominator_changes_regime_monotone`: adding an obligation changes the denominator, regime `monotone`. A tombstone on a weight-0 obligation gives Broken with the same denominator | Same | A repeated line changes a weight, regime `monotone` | — | Tombstoning a failure raises 1 of 2 to 1 of 1 and is flagged |

Three further results:

- `exact_below_2_64`: when the live weights total less than 2^64, the 64-bit results equal the
  exact ones. With the reported weights (at most 120 × 1.5 = 180 per requirement) overflow needs
  about 10^17 requirements. **F2 is a defect of the binary's input handling, not a practical
  risk to a real grade.** It matters for one reason: a single hostile or corrupt weight turns
  the output into nonsense that still prints `monotone` and exits 0.
- `fold_nodup`: when ids are distinct, no line is lost: the ledger sums are the plain sums of
  the lines. So F3 is entirely about repeated ids.
- `order_matters`: with repeated ids the score is not a function of the set of lines.

What the maintainer's claim amounts to, precisely: `earned_upgrade` is the monotonicity theorem
for "id-preserving, penalty-free" transitions, and it holds in the model. The second half of the
suggested theorem ("and Broken whenever the denominator changes") is false. What is true is the
definition itself: Broken exactly when a tombstone is present.

## 5. Does the model match the binary?

**A theorem here is about the model.** If the model and the binary differ on some input, the
theorem says nothing about the binary on that input. The ways I tied them together:

| Evidence | Covers | Does not cover |
|---|---|---|
| 25 hand-chosen probes compiled as Lean `example`s (Appendix A, sections 4 and the 64-bit one) | The duplicate rule, wraparound, saturation | Anything not listed |
| Differential test, Appendix C: random inputs go through the binary, and each result becomes a Lean `example` that the model must reproduce by `decide`. Two runs of 400 cases (seeds 20261220 and 7): **all 800 agreed** | Up to 6 lines, 4 ids, 10 weights including 0, 2^63 and 2^64 − 1, statuses `pass`, `fail`, `maybe` | Long inputs, text parsing, exit codes, `percent_closed` |
| Disassembly of the scoring routine | The shape of the two sums, the saturating subtraction, the tombstone skip | It is not source, and I read one routine |
| The maintainer's description | Agrees with the model on everything except section 3.4 | I have not seen the source |

Not covered by anything: tombstones through any real input, the float `percent_closed`, the
whole evidence rollup (no binary entry point was probed; section 6 models reported numbers
only), and the `grade` subcommand that produces the dashboard headline.

**Proposal for a lasting test.** Each is small and none needs trust in me:

1. Keep `difftest.lua` and run it whenever the forge image changes the `tillandsias-plan`
   version. It takes about 3 seconds for 400 cases. A failing `example` is a model mismatch.
2. Ask upstream (operator's call, section 9) to turn P1 to P5 into property tests in
   `obligation.rs`, using the counterexamples in Appendix A as regression inputs.
3. When the source can be read, replace "read from the binary" with a line-by-line comparison,
   and model the 7-state chain's use outside `score-checks` (where `earned_at` may differ per
   obligation: the routine reads it per obligation).

## 6. The evidence rollup (reported numbers, modelled)

Reported: `requirement_cc = weighted_obligation × earned_credit + penalties`, clamped to
`[0, weighted_obligation]`; `spec_cc` = sum / obligation budget; `project_cc` = budget-weighted
mean.

- Weights: must 100, must_not 100, should 40, invariant 120, positive_litmus 80,
  negative_litmus 100, runtime_trace 60.
- Multipliers: critical_path 1.5, security_boundary 1.5, user_visible 1.25, internal_helper 0.5.
- Credit: spec_active .10, stable_id .10, impl_trace .15, litmus_pos .20, litmus_neg .20,
  runtime_trace .15, rust_relevance .10, provenance_current .10.
- Caps: 50 % with no litmus; 70 % with no negative case on MUST or MUST NOT; 80 % for a security
  boundary with no runtime or manual evidence; 85 % with stale provenance; 40 % for an ambiguous
  requirement.
- Penalties: ghost_trace −50, dead_or_missing_spec −100, litmus_flaky −80, untested_must −70,
  metric_gaming_suspected −120.

**Inferred, not reported:** that a cap limits the credit fraction before penalties are added,
that several caps combine by taking the smallest, and that penalties are in absolute cc. Which
condition triggers which penalty is not modelled; the penalty is an input.

| | Result | Theorem |
|---|---|---|
| R1 | A requirement never scores above its weight or below 0 | `cc100_le` |
| R2 | With the weight fixed, more capped credit and no more penalty never lowers the score | `cc100_mono` |
| R3 | **The credits total 1.10.** My first statement, that they total 1.00, was refuted by `decide`. A requirement gets full marks without `rust_relevance`, or without `spec_active`, or without `stable_id` | `credit_all`, `full_without_full_evidence` |
| R3b | So the first 10 cc of penalty on a fully evidenced 100 cc requirement cost nothing. This depends on the formula being applied as reported, with no limit at 1.00 before the penalty | `penalty_absorbed` |
| R4 | The two layers disagree on the same fact. A MUST with a positive litmus and no negative one is 100 % of its weight in `score-checks` and 70 % in the rollup | compiled `example` |
| R5 | The lower clamp hides penalty size. On a 20 cc requirement, `metric_gaming_suspected` (−120) scores the same as a −22 penalty and the same as having no evidence at all. Gaming a light requirement is cheap | `clamp_hides_penalty` |
| R6 | New evidence can lower the score if it brings a penalty: a positive litmus adds 20 cc to a 100 cc requirement, and if it is flaky the requirement drops from 35 cc to 0 | `evidence_with_penalty_lowers` |
| R7 | A penalty is absolute and a credit is a fraction of the weight, so −50 erases a 20 cc requirement and takes a 180 cc one to 148 | compiled `example` |

R6 is the behaviour the maintainer excludes from the monotone band ("add no penalties"), so it
is expected. R3 is not expected by anything I was given. It may be a transcription error in the
numbers relayed to me, or the clamp may be meant to absorb it. Either way it is worth one
question upstream.

## 7. So can the score be trusted?

Yes, as a **count of checked obligations**, under five conditions that the scorer does not
enforce and a caller must:

| # | Condition | Without it |
|---|---|---|
| C1 | Every id appears once | F3: failures vanish, order matters |
| C2 | Every weight is at least 1 | F4: a failing obligation is invisible |
| C3 | The weights total less than 2^64 | F2 |
| C4 | The third word is exactly `pass` or `fail` | F7: typos score as failures, silently |
| C5 | There is at least one obligation | 0 of 0 reads as 0 %, or as "nothing to do" |

Under C1 to C5, `fold_nodup` and `exact_below_2_64` connect the binary's arithmetic to the exact
model, and P1 to P4 hold. P5 becomes "100 % exactly when every live obligation passes".

No, as anything more:

- The regime flag does not detect a changed denominator (F5). Two grades can be compared only if
  someone has checked that the id set and the weights are the same.
- The score is exactly as good as the obligations. Nothing in the arithmetic knows whether a
  check can fail, or whether the obligations cover what matters. The maintainer's own list of
  weaknesses (section 2) is about this, and no theorem here touches it.

## 8. Part 2: grading Lean progress

### 8.1 What is different about Lean

- The final judge is exact and already exists: `scripts/check_proofs.lua`. A grade cannot add to
  it. Its only job is to describe the state of work that is **not** finished.
- A proof in progress has a real structure: a skeleton of lemmas ending in `sorry` (runtime
  design, D6 step 3 and section 15.1). Lean can report, for each lemma, whether its own
  transitive dependencies still contain `sorryAx`. `lean/CheckProof.lean` already walks that
  graph (`reach`).
- The statement can be wrong while the proof is perfect (runtime design, D3 and D4).

### 8.2 Principles

1. **Only script-checkable obligations count,** plus one human signature (the statement
   review), which is checked by its hash.
2. **Two lanes, never summed:** the statement and the proof. A kernel-checked proof of an
   unreviewed statement and a reviewed statement with no proof are different situations, and one
   number would make them look alike.
3. **The scorer's five conditions (C1 to C5) are enforced by our own lint** before anything is
   scored.
4. **Unobservable is a gap, not a zero** (the CentiColon rule). Without Lean, or with a stale
   lock, the grade is "not measured", with the date of the last measurement.
5. **1 cc is 1/100 of a closure point of an auditable proof obligation.** Like the original, it
   is not confidence, effort or proof of correctness.

### 8.3 Obligations for one theorem

Ids are `<problem-id>/<name>`. "Decided by" names the existing mechanism.

**Statement lane (500 cc)**

| Id | Earned when | Decided by | Weight |
|---|---|---|---|
| `s.locked` | The statement file compiles and its hash is in `lean/statements.lock` | `check_proofs.lua` | 60 |
| `s.source` | Source URL, upstream commit and licence are present (CLAUDE.md section 3) | the export script | 60 |
| `s.satisfiable` | The compiled vacuity tests pass: hypotheses have a witness, definitions are not degenerate (D3 rows 1 and 2) | Lean, in the gate | 100 |
| `s.not-cheap` | Cheap automation closes neither the statement nor its negation (D3 rows 3 and 4) | the runner | 80 |
| `s.reviewed` | `lean/reviews.json` holds an approval for the current hash (D4) | hash comparison; the approval itself is a person's | 200 |

**Proof lane (1000 cc)**

| Id | Earned when | Decided by | Weight |
|---|---|---|---|
| `p.shape` | The proof file declares the trusted statement: `CheckProof` answers `has-sorry` or better, not `rejected` | `CheckProof.lean` | 50 |
| `p.leaf.<hash>` | This lemma is **closed**: its transitive axioms are within the standard three (so no `sorryAx` anywhere below it) | a `--tree` mode of `CheckProof.lean`, to be written | shares of 800 (section 8.4) |
| `p.checked` | `check_proofs.lua` says `kernel-checked` | `check_proofs.lua` | 100 |
| `p.journal` | A journal snapshot exists for the current proof file blob (`journal.md`, J1 and J4) | `journal.lua lint` | 50 |

The weights are a proposal and the operator's to set (section 10). Their only firm property is
that each lane's total is fixed.

`p.checked` is separate from the leaves because all leaves can be closed while the theorem is
not accepted: an extra axiom, `native_decide`, or a failed kernel replay.

### 8.4 The skeleton rule

The proof skeleton is a tree. The root is the theorem. A node's children are the lemmas its
proof was split into. A **leaf** is a lemma that has not been split.

1. **The budget is conserved.** The root holds 800 cc. When a lemma is split, its budget is
   divided among its children. Children bring no budget of their own.
2. **Only leaves earn, and only when closed.** Inner nodes and the glue between lemmas carry no
   weight. A lemma "proved with `sorry`" earns nothing: stating a lemma is free.
3. **Cheap pieces are nearly weightless.** At split time each child goes through the cheap list
   of D6 step 2 (`exact?`, `simp`, `grind`, `aesop`, `omega`, `decide`, short time limit). A
   child that falls to it gets weight 1. The rest of the budget is divided equally among the
   other children, with the integer remainder going to the first ones in id order. Weight 1 and
   not 0, because of F4.
4. **Identity is mechanical.** A leaf's id is the hash of its elaborated statement (the type
   Lean prints) plus its parent's id. Editing a lemma's statement makes a new obligation and
   retires the old one. This removes the CentiColon weakness "identity across edits rests on the
   author".
5. **Weights are fixed at split time** and written to the journal. Nobody adjusts a weight later
   because a lemma turned out easy or hard.

Proved in the model (Appendix A, section 6):

- `split_invariant`: replacing an open obligation by open pieces of the same total weight
  changes neither earned nor the denominator.
- `split_closed`: closing all the pieces earns exactly the weight of the lemma that was split.

So a theorem's proof-lane denominator is always 1000, whatever the plan.

### 8.5 Regime: a changed plan

- A **plan epoch** is a maximal run of snapshots with the same set of leaf ids and weights,
  apart from splits. A split refines the plan; it does not start an epoch.
- Abandoning or restating a lemma starts a new epoch. Its obligations are retired, their ids are
  never reused, and the budget they held returns to their parent to be divided again.
- **The regime is computed from two consecutive ledgers** (D3), because F5 shows a per-ledger
  flag cannot do it:

| Regime | Condition between the previous ledger and this one |
|---|---|
| `monotone` | Same ids, same weights |
| `refined` | Only splits: every removed id was open, and its weight equals the total of the ids that replaced it |
| `replanned` | Anything else. The record names the retired ids and the cc that was un-earned |
| `unmeasured` | No Lean, a stale lock, or the lint failed |

- Within `monotone` and `refined` steps, `earned_upgrade` and `split_invariant` apply: the grade
  cannot fall unless a closed lemma is reopened. Across a `replanned` step the grade may fall,
  and it should: closed lemmas of a dead plan are true and no longer count.
- Because the denominator is fixed, a replan shows up as a drop in earned, never as a quietly
  smaller denominator.

### 8.6 The traps, directly

| Trap | What this design does | What is left |
|---|---|---|
| Counting `sorry`s rewards splitting a trivial goal into many pieces | Splits earn nothing (`split_invariant`). Pieces that cheap automation closes weigh 1 | A piece that is easy but not cheap still gets an equal share |
| One remaining hard lemma can be all the difficulty | The display always names the **largest open share** and the number of open leaves. The grade is never shown without them | **Not solved.** No rule here measures difficulty. A proof can stand at 90 % with all of its difficulty in the remaining 10 % |
| A wrong plan can score 95 % and be worthless | The proof lane is labelled "conditional on the plan". An open leaf may be false, and then every closed lemma that only that plan needed is worth nothing. Each new leaf gets the same cheap test on its negation as a statement does (D3 row 4), which catches the crudest false lemmas | **Not solved.** Only closing the root shows the plan was right |
| A changed plan changes the denominator | The denominator is fixed per theorem. A replan is a named regime with the un-earned cc recorded | Grades from different epochs are still not comparable as "progress" |
| A proof of the wrong statement | Lanes are separate. While `s.satisfiable` fails or a "statement suspect" report is open (D6), the proof lane is shown as "on hold", not as a number | Review is a person's opinion (D4) |
| Gaming the metric by an agent paid in cc | Weights are fixed at split time, ids are hashes, the lint refuses duplicates and zero weights, and agents never write `reviews.json` | An agent chooses how to split. Telemetry (runtime design, 15.5) must not rank agents by cc |

### 8.7 What the number must never be read as

- **Not a probability** that the theorem is true, that the plan is right, or that the proof will
  be finished.
- **Not time left.** Neither the grade nor its velocity predicts a date. The last lemma can take
  longer than all the others together, or forever.
- **Not a share of the difficulty or the work.** Shares are equal by rule, not by effort.
- **Not comparable across theorems.** Every theorem has the same budget, whether it is a
  textbook exercise or an open problem.
- **Not acceptance.** 100 % in both lanes without `kernel-checked` from `check_proofs.lua` is
  not a proof, and `kernel-checked` does not need the grade.
- **Not a judgement of an agent or a model.**

### 8.8 What to show instead of one number

A single percentage is misleading here, for the reasons in 8.6 that are marked "not solved". So:

- **Headline: the verdict and the facts.** The existing badges of D5 ("Kernel-checked here",
  "Statement reviewed by …"), and for a proof in progress one line of counts, for example:
  "5 of 7 lemmas closed · 2 open, the larger holds 400 of 800 cc · plan 3".
- **The tree.** The skeleton with each lemma closed or open, from the journal snapshot
  (`website.md` owns the layout).
- **The cc values, per lane, in the detail view only,** each with its regime and the sentence
  "conditional on the current plan; not a probability and not time left".
- **History as steps with breaks.** A new plan epoch starts a new segment. No trend line and no
  extrapolation.
- **Gaps in words.** "Not measured since 2026-12-18 (no Lean in this build)".

### 8.9 A whole project

- **No project percentage.** A budget-weighted mean over problems of very different size would
  say that one finished exercise equals one finished Erdős problem.
- Show a table instead: problems by verdict (kernel-checked, in progress, statement only, open)
  and by statement lane (reviewed or not).
- **Residual debt, as a count, in the spirit of `R`:** open leaves + unearned statement-lane
  obligations + problems with no statement file. A count of open items, with the same warnings
  as 8.7. Its change per week is a fact about activity, not a forecast.

### 8.10 How it would be built (not built)

1. `lean/CheckProof.lean --tree <decl> <proof module>`: print each lemma under the proof
   namespace with its statement hash, its parent and whether `sorryAx` is reachable. It reuses
   `reach`.
2. `scripts/grade_proofs.lua`: build the ledger lines, run the lint (C1 to C5), compute the
   regime against the previous snapshot's ledger, and write the result into the journal
   snapshot. It scores with its own integer sum and, where `tillandsias-plan` is present,
   **also** pipes the same lines to `score-checks` and fails if the two disagree. That keeps the
   binary as a second opinion without depending on it.
3. The export copies the grade into `assets/problems.json` beside `check`, never into it.
4. Gate: the cheat suite of `check_proofs.lua --cheats` gains grade cases: a split must not
   raise the grade; a duplicate id, a zero weight and an unknown status must be refused; a
   restated lemma must give `replanned`.

First candidate: `erdos-1084-easy-upper-d2`, whose proof is already split into lemma files.

## 9. What could be sent upstream (the operator decides; nothing was sent)

1. Refuse repeated ids in `score-checks`, or define and document the merge.
2. Use checked addition and refuse on overflow, as malformed input is refused.
3. Refuse a status that is neither `pass` nor `fail`, as the documentation already says.
4. Refuse a weight of 0, or report zero-weight failures separately.
5. Report 0 of 0 as its own regime ("empty"), not as `monotone`.
6. Make the regime a function of two ledgers, or rename it to what it is: "a tombstone is
   present".
7. Check the evidence credits: as relayed they total 1.10.
8. Offer the Lean model and its counterexamples as test vectors.

## 10. Questions only the operator can answer

1. **Name.** May this grade be called CentiColons, or should it have its own name so that
   nobody adds it to the Tillandsias figure?
2. **Weights.** Are the lane budgets and the weights in 8.3 acceptable as a start? In
   particular, should `s.reviewed` weigh 200 of 500?
3. **Headline.** Do you accept no percentage on the board's front (8.8), with cc only in the
   detail view?
4. **Project level.** Do you accept no project percentage (8.9)?
5. **Upstream.** Which of the items in section 9 should go to the Tillandsias maintainer, and
   who sends them?
6. **Credits.** Is 1.10 the real total upstream, or was a number mis-relayed?
7. **Cheap leaves.** Weight 1 for a lemma that cheap automation closes: acceptable, given that
   it makes a long routine computation worth almost nothing?
8. **Lean model.** Should Appendix A live in the repository (for example under
   `lean/Meta/`), so that the differential test can run in the gate? Today it exists only in this
   file and in the build cache.

## Appendix A. The Lean model

Checked with Lean 4.37.1: `lake env lean .lake/tmp-centicolon/CentiColon.lean`, run in `lean/`.
Exit code 0, no errors, no warnings, no `sorry`. It imports nothing beyond core Lean.

```lean
/-!
# A model of the CentiColon scorer, and what can be proved about it

Core Lean only (no Mathlib import). Checked with Lean 4.37.1 by
`lake env lean .lake/tmp-centicolon/CentiColon.lean` in `lean/`.

Every statement here is about the MODEL. It says something about `tillandsias-plan
score-checks` only as far as the model matches the binary; the `example`s in section 4 that
are marked "probe" are the input/output pairs observed on the binary, so they pin the model
to it at those points and nowhere else.
-/

namespace CentiColon

/-! ## 1. The obligation ledger and the ranking function, over unbounded naturals -/

/-- One obligation. `state` and `need` are ranks in the 7-chain
Absent 0 < Declared 1 < Traced 2 < PositivelyTested 3 < NegativelyTested 4 < RuntimeObserved 5
< EvidenceBundled 6. `need` is `earned_at`. -/
structure Ob where
  id : Nat
  weight : Nat
  state : Nat
  need : Nat
  tomb : Bool
deriving Repr, DecidableEq

def Ob.live (o : Ob) : Bool := !o.tomb
def Ob.earns (o : Ob) : Bool := !o.tomb && decide (o.need ≤ o.state)

/-- Sum of the weights of the obligations that are not tombstoned. -/
def den : List Ob → Nat
  | [] => 0
  | o :: os => (if o.live then o.weight else 0) + den os

/-- Sum of the weights of live obligations whose state reached `earned_at`. -/
def earned : List Ob → Nat
  | [] => 0
  | o :: os => (if o.earns then o.weight else 0) + earned os

def residual (l : List Ob) : Nat := den l - earned l

inductive Regime | monotone | broken
deriving Repr, DecidableEq

/-- As reported and as read from the binary: Broken exactly when some obligation is tombstoned. -/
def regime (l : List Ob) : Regime := if l.any (·.tomb) then .broken else .monotone

theorem earns_live {o : Ob} (h : o.earns = true) : o.live = true := by
  simp [Ob.earns] at h; simp [Ob.live, h.1]

/-- P1. Earned never exceeds the denominator. -/
theorem earned_le_den : ∀ l : List Ob, earned l ≤ den l
  | [] => Nat.le_refl 0
  | o :: os => by
    have ih := earned_le_den os
    cases he : o.earns
    · simp [earned, den, he]; omega
    · simp [earned, den, he, earns_live he]; omega

/-- P2. Earned plus residual is the denominator. -/
theorem earned_add_residual (l : List Ob) : earned l + residual l = den l := by
  have := earned_le_den l; unfold residual; omega

/-- An id-preserving, weight-preserving, tombstone-preserving change in which no state goes down.
This is the class of transitions for which the maintainer claims monotonicity. -/
structure Upgrade (f : Ob → Ob) : Prop where
  weight : ∀ o, (f o).weight = o.weight
  need : ∀ o, (f o).need = o.need
  tomb : ∀ o, (f o).tomb = o.tomb
  state : ∀ o, o.state ≤ (f o).state

theorem den_upgrade {f} (h : Upgrade f) : ∀ l, den (l.map f) = den l
  | [] => rfl
  | o :: os => by simp [den, Ob.live, h.weight, h.tomb, den_upgrade h os]

/-- P3. Under such a change the earned score never goes down and the denominator is unchanged,
so the percentage never goes down. "Fixing one check" is the special case below. -/
theorem earned_upgrade {f} (h : Upgrade f) : ∀ l, earned l ≤ earned (l.map f)
  | [] => Nat.le_refl 0
  | o :: os => by
    have ih := earned_upgrade h os
    have hs := h.state o
    cases he : o.earns
    · simp [earned, he]; omega
    · have : (f o).earns = true := by
        simp [Ob.earns, h.tomb, h.need] at he ⊢
        exact ⟨he.1, Nat.le_trans he.2 hs⟩
      simp [earned, he, this, h.weight]; omega

theorem regime_upgrade {f} (h : Upgrade f) (l : List Ob) : regime (l.map f) = regime l := by
  simp [regime, List.any_map, Function.comp_def, h.tomb]

/-- Fixing the check with id `i`: raise its state to what it needs. -/
def fix (i : Nat) (o : Ob) : Ob := if o.id = i then { o with state := max o.state o.need } else o

theorem fix_upgrade (i : Nat) : Upgrade (fix i) where
  weight o := by unfold fix; split <;> rfl
  need o := by unfold fix; split <;> rfl
  tomb o := by unfold fix; split <;> rfl
  state o := by unfold fix; split <;> simp <;> omega

theorem fix_never_lowers (i : Nat) (l : List Ob) :
    earned l ≤ earned (l.map (fix i)) ∧ den (l.map (fix i)) = den l :=
  ⟨earned_upgrade (fix_upgrade i) l, den_upgrade (fix_upgrade i) l⟩

/-- P4a. Adding a live obligation that does not earn never raises the ratio
(`earned/den` compared by cross-multiplication, so no division by zero is involved). -/
theorem add_unearned_not_higher (o : Ob) (l : List Ob) (h : o.earns = false) :
    earned (o :: l) * den l ≤ earned l * den (o :: l) := by
  simp [earned, den, h]
  exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)

/-- P4b. Adding an obligation that earns never lowers the ratio. -/
theorem add_earned_not_lower (o : Ob) (l : List Ob) (h : o.earns = true) :
    earned l * den (o :: l) ≤ earned (o :: l) * den l := by
  have hle := Nat.mul_le_mul_left o.weight (earned_le_den l)
  simp [earned, den, h, earns_live h, Nat.mul_add, Nat.add_mul]
  rw [Nat.mul_comm (earned l) o.weight]; omega

/-- P5. Earned equals the denominator exactly when every obligation is tombstoned, earns, or
weighs nothing. This is weaker than "every obligation passes": see `full_with_a_failure`. -/
theorem full_iff : ∀ l : List Ob,
    earned l = den l ↔ ∀ o ∈ l, o.tomb = true ∨ o.earns = true ∨ o.weight = 0
  | [] => by simp [earned, den]
  | o :: os => by
    have ih := full_iff os
    have hle := earned_le_den os
    cases he : o.earns
    · cases ht : o.tomb
      · simp [earned, den, he, Ob.live, ht, ← ih]; omega
      · simp [earned, den, he, Ob.live, ht, ← ih]
    · simp [earned, den, he, earns_live he, ← ih]

/-- The reported `percent_closed` is 0 when the denominator is 0, so "100 %" means this. -/
def is100 (l : List Ob) : Prop := den l ≠ 0 ∧ earned l = den l
instance (l : List Ob) : Decidable (is100 l) := by unfold is100; infer_instance

/-! ### What fails already without overflow -/

def ob (id w : Nat) (pass : Bool) : Ob := ⟨id, w, if pass then 3 else 0, 3, false⟩

/-- Empty input: every obligation passes (there are none) and the grade is not 100 %. -/
example : (∀ o ∈ ([] : List Ob), o.earns = true) ∧ ¬ is100 [] := by simp [is100, den]

/-- 100 % with a failing obligation: a weight of 0 is invisible. Probe: `a 1 pass`, `b 0 fail`
printed earned 1, denominator 1. -/
theorem full_with_a_failure : is100 [ob 0 1 true, ob 1 0 false] ∧ (ob 1 0 false).earns = false := by
  decide

/-- Tombstoning a failing obligation raises 1/2 to 1/1 with nothing fixed. The regime does say so. -/
example :
    let before := [ob 0 1 true, ob 1 1 false]
    let after := [ob 0 1 true, { ob 1 1 false with tomb := true }]
    (earned before, den before, regime before) = (1, 2, .monotone) ∧
    (earned after, den after, regime after) = (1, 1, .broken) := by decide

/-- REFUTED: "Broken whenever the denominator changes". Adding an obligation changes the
denominator and the regime stays monotone. Probe: `a 1 pass` gives 1 of 1, and adding `b 1 fail`
gives 1 of 2, both `monotone`. -/
theorem denominator_changes_regime_monotone :
    den [ob 0 1 true] ≠ den [ob 0 1 true, ob 1 1 false] ∧
    regime [ob 0 1 true] = .monotone ∧ regime [ob 0 1 true, ob 1 1 false] = .monotone := by decide

/-- Deleting a failing obligation outright (no tombstone) raises 1/2 to 1/1, regime monotone. -/
example : (earned [ob 0 1 true], den [ob 0 1 true], regime [ob 0 1 true]) = (1, 1, .monotone) := by
  decide

/-- The converse fails too: a tombstone on a weightless obligation leaves the denominator alone
and the regime is Broken. -/
example :
    den [ob 0 1 true, ob 1 0 false] = den [ob 0 1 true, { ob 1 0 false with tomb := true }] ∧
    regime [ob 0 1 true, { ob 1 0 false with tomb := true }] = .broken := by decide

/-- Changing a weight changes the denominator, regime monotone. -/
example : den [ob 0 1 false] ≠ den [ob 0 5 false] ∧ regime [ob 0 5 false] = .monotone := by decide

/-! ## 2. The same sums in 64-bit wrapping arithmetic

A chain of wrapping `u64` additions equals the natural-number sum modulo 2^64, and a saturating
subtraction is natural-number truncated subtraction. -/

def M : Nat := 2 ^ 64
def den64 (l : List Ob) : Nat := den l % M
def earned64 (l : List Ob) : Nat := earned l % M
def residual64 (l : List Ob) : Nat := den64 l - earned64 l

/-- When the total live weight is below 2^64 the 64-bit scorer equals the exact one. -/
theorem exact_below_2_64 (l : List Ob) (h : den l < M) :
    den64 l = den l ∧ earned64 l = earned l ∧ residual64 l = residual l := by
  have hle := earned_le_den l
  have h1 : den64 l = den l := Nat.mod_eq_of_lt h
  have h2 : earned64 l = earned l := Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hle h)
  exact ⟨h1, h2, by simp [residual64, residual, h1, h2]⟩

def big : Nat := 2 ^ 63

/-- P1 fails: earned exceeds the denominator. -/
theorem earned_gt_den_64 :
    earned64 [ob 0 big true, ob 1 big false] = big ∧ den64 [ob 0 big true, ob 1 big false] = 0 := by
  decide

/-- P2 fails: earned + residual is not the denominator. -/
theorem sum_identity_fails_64 :
    let l := [ob 0 big true, ob 1 big false]
    earned64 l + residual64 l ≠ den64 l := by decide

/-- P3 fails: fixing a check lowers earned from 2^63 to 0. -/
theorem fix_lowers_64 :
    let l := [ob 0 big true, ob 1 big false]
    earned64 l = big ∧ earned64 (l.map (fix 1)) = 0 := by decide

/-- P5 fails: everything fails, and earned = denominator = 0 = residual. -/
theorem all_fail_no_residual_64 :
    let l := [ob 0 (M - 1) false, ob 1 1 false]
    (earned64 l, den64 l, residual64 l) = (0, 0, 0) := by decide

/-! ## 3. From input lines to the ledger: duplicates

Observed: for a repeated id the LAST weight is kept and `pass` is sticky (a join), whatever the
order. Any third word other than exactly `pass` counts as `fail`. -/

structure Line where
  id : Nat
  weight : Nat
  pass : Bool
deriving Repr, DecidableEq

def Line.toOb (ln : Line) : Ob := ob ln.id ln.weight ln.pass

def upsert (ln : Line) : List Ob → List Ob
  | [] => [ln.toOb]
  | o :: os =>
    if o.id = ln.id then { o with weight := ln.weight, state := max o.state ln.toOb.state } :: os
    else o :: upsert ln os

def fold (ls : List Line) : List Ob := ls.foldl (fun acc ln => upsert ln acc) []

/-- What the binary prints: (earned, denominator, residual). -/
def score (ls : List Line) : Nat × Nat × Nat :=
  (earned64 (fold ls), den64 (fold ls), residual64 (fold ls))

def wsum : List Line → Nat
  | [] => 0
  | ln :: ls => ln.weight + wsum ls
def psum : List Line → Nat
  | [] => 0
  | ln :: ls => (if ln.pass then ln.weight else 0) + psum ls

theorem toOb_earns (ln : Line) : ln.toOb.earns = ln.pass := by
  cases h : ln.pass <;> simp [Line.toOb, ob, Ob.earns, h]

theorem upsert_fresh (ln : Line) : ∀ acc : List Ob, (∀ o ∈ acc, o.id ≠ ln.id) →
    den (upsert ln acc) = den acc + ln.weight ∧
    earned (upsert ln acc) = earned acc + (if ln.pass then ln.weight else 0)
  | [], _ => by cases h : ln.pass <;> simp [upsert, den, earned, Line.toOb, ob, Ob.live, Ob.earns, h]
  | o :: os, h => by
    have hne : o.id ≠ ln.id := h o (by simp)
    have ih := upsert_fresh ln os (fun o ho => h o (by simp [ho]))
    simp [upsert, hne, den, earned, ih]; omega

theorem upsert_ids (ln : Line) : ∀ (acc : List Ob) (o : Ob), o ∈ upsert ln acc →
    o.id = ln.id ∨ ∃ p ∈ acc, p.id = o.id
  | [], o, h => by simp [upsert] at h; simp [h, Line.toOb, ob]
  | p :: ps, o, h => by
    unfold upsert at h
    split at h
    · rename_i hp
      rcases List.mem_cons.1 h with h | h
      · left; simp [h, hp]
      · right; exact ⟨o, by simp [h], rfl⟩
    · rcases List.mem_cons.1 h with h | h
      · right; exact ⟨p, by simp, by simp [h]⟩
      · rcases upsert_ids ln ps o h with h | ⟨q, hq, hqo⟩
        · left; exact h
        · right; exact ⟨q, by simp [hq], hqo⟩

theorem foldl_nodup : ∀ (ls : List Line) (acc : List Ob),
    (ls.map (·.id)).Nodup → (∀ o ∈ acc, ∀ ln ∈ ls, o.id ≠ ln.id) →
    den (ls.foldl (fun acc ln => upsert ln acc) acc) = den acc + wsum ls ∧
    earned (ls.foldl (fun acc ln => upsert ln acc) acc) = earned acc + psum ls
  | [], acc, _, _ => by simp [wsum, psum]
  | ln :: ls, acc, hnd, hdis => by
    have hnd' : (∀ x ∈ ls, ¬x.id = ln.id) ∧ (ls.map (·.id)).Nodup := by simpa using hnd
    have hf := upsert_fresh ln acc (fun o ho => hdis o ho ln (by simp))
    have ih := foldl_nodup ls (upsert ln acc) hnd'.2 (by
      intro o ho l' hl'
      rcases upsert_ids ln acc o ho with h | ⟨p, hp, hpo⟩
      · intro heq
        exact hnd'.1 l' hl' (by omega)
      · rw [← hpo]; exact hdis p hp l' (by simp [hl']))
    simp [List.foldl, wsum, psum, ih, hf]; omega

/-- With distinct ids the ledger is the plain sum of the lines: no line is lost. -/
theorem fold_nodup (ls : List Line) (h : (ls.map (·.id)).Nodup) :
    den (fold ls) = wsum ls ∧ earned (fold ls) = psum ls := by
  have := foldl_nodup ls [] h (by simp)
  simpa [fold, den, earned] using this

/-! ## 4. Probes: the model reproduces the binary on these inputs

Ids: a = 0, b = 1. Each right-hand side is what `tillandsias-plan score-checks` printed. -/

def u64max : Nat := 18446744073709551615

example : score [] = (0, 0, 0) := by decide                                          -- probe
example : score [⟨0, 1, true⟩, ⟨1, 1, false⟩] = (1, 2, 1) := by decide               -- probe
example : score [⟨0, 1, true⟩, ⟨0, 1, false⟩] = (1, 1, 0) := by decide               -- probe
example : score [⟨0, 1, false⟩, ⟨0, 1, true⟩] = (1, 1, 0) := by decide               -- probe
example : score [⟨0, 1, true⟩, ⟨0, 5, false⟩] = (5, 5, 0) := by decide               -- probe
example : score [⟨0, 5, false⟩, ⟨0, 1, true⟩] = (1, 1, 0) := by decide               -- probe
example : score [⟨0, 5, true⟩, ⟨0, 1, false⟩] = (1, 1, 0) := by decide               -- probe
example : score [⟨0, 1, false⟩, ⟨0, 5, false⟩] = (0, 5, 5) := by decide              -- probe
example : score [⟨0, 3, true⟩, ⟨0, 2, false⟩] = (2, 2, 0) := by decide               -- probe
example : score [⟨0, 1, true⟩, ⟨1, 2, false⟩, ⟨0, 4, false⟩] = (4, 6, 2) := by decide -- probe
example : score [⟨0, 1, true⟩, ⟨0, 0, false⟩] = (0, 0, 0) := by decide               -- probe
example : score [⟨0, 1, true⟩, ⟨1, 1, false⟩, ⟨1, 0, false⟩] = (1, 1, 0) := by decide -- probe
example : score [⟨0, 1, true⟩, ⟨1, 0, false⟩] = (1, 1, 0) := by decide               -- probe
example : score [⟨0, u64max, true⟩] = (u64max, u64max, 0) := by decide               -- probe
example : score [⟨0, u64max, true⟩, ⟨1, 1, true⟩] = (0, 0, 0) := by decide           -- probe
example : score [⟨0, u64max, true⟩, ⟨1, 1, false⟩] = (u64max, 0, 0) := by decide     -- probe
example : score [⟨0, u64max, false⟩, ⟨1, 1, true⟩] = (1, 0, 0) := by decide          -- probe
example : score [⟨0, u64max, false⟩, ⟨1, 2, true⟩] = (2, 1, 0) := by decide          -- probe
example : score [⟨0, u64max, false⟩, ⟨1, 1, false⟩] = (0, 0, 0) := by decide         -- probe
example : score [⟨0, u64max, true⟩, ⟨1, u64max, true⟩] = (u64max - 1, u64max - 1, 0) := by
  decide                                                                             -- probe
example : score [⟨0, u64max, false⟩, ⟨1, u64max, true⟩, ⟨2, 5, true⟩] = (4, 3, 0) := by
  decide                                                                             -- probe
example : score [⟨0, big, true⟩, ⟨1, big, true⟩] = (0, 0, 0) := by decide            -- probe
example : score [⟨0, big, true⟩, ⟨1, big, false⟩] = (big, 0, 0) := by decide         -- probe
example : score [⟨0, big - 1, true⟩, ⟨1, 1, true⟩] = (big, big, 0) := by decide      -- probe

/-! ### Consequences of the duplicate rule -/

/-- A failure vanishes behind an earlier or later pass of the same id. -/
theorem duplicate_hides_failure :
    score [⟨0, 1, true⟩, ⟨0, 1, false⟩] = (1, 1, 0) ∧ score [⟨0, 1, false⟩, ⟨0, 1, true⟩] = (1, 1, 0) := by
  decide

/-- The score depends on the order of the lines. -/
theorem order_matters :
    score [⟨0, 1, true⟩, ⟨0, 5, false⟩] ≠ score [⟨0, 5, false⟩, ⟨0, 1, true⟩] := by decide

/-- Appending a FAILING line raises earned from 1 to 5. -/
theorem failing_line_raises_earned :
    score [⟨0, 1, true⟩] = (1, 1, 0) ∧ score [⟨0, 1, true⟩, ⟨0, 5, false⟩] = (5, 5, 0) := by decide

/-- Appending a failing line raises the grade from 1 of 2 to 1 of 1, regime monotone. -/
theorem failing_line_raises_percentage :
    score [⟨0, 1, true⟩, ⟨1, 1, false⟩] = (1, 2, 1) ∧
    score [⟨0, 1, true⟩, ⟨1, 1, false⟩, ⟨1, 0, false⟩] = (1, 1, 0) ∧
    regime (fold [⟨0, 1, true⟩, ⟨1, 1, false⟩, ⟨1, 0, false⟩]) = .monotone := by decide

/-- P4 fails in 64 bits: adding a FAILING obligation with a new id raises 1 of 4 to 1 of 1.
Probe: both lines are what the binary printed. -/
theorem failing_obligation_raises_percentage_64 :
    score [⟨0, 1, true⟩, ⟨1, 3, false⟩] = (1, 4, 3) ∧
    score [⟨0, 1, true⟩, ⟨1, 3, false⟩, ⟨2, M - 3, false⟩] = (1, 1, 0) := by decide

/-! ## 5. The evidence rollup (second layer), as reported by the maintainer

`requirement_cc = clamp(weighted_obligation × earned_credit + penalties, 0, weighted_obligation)`.
Credits and caps are in hundredths, so all arithmetic is exact. INFERRED, not reported: that a
cap limits the credit fraction before penalties are added, and that several caps combine by
minimum. Which condition triggers which penalty is not modelled: `pen` is an input. -/

structure Ev where
  specActive : Bool
  stableId : Bool
  implTrace : Bool
  litPos : Bool
  litNeg : Bool
  runtime : Bool
  rust : Bool
  provCurrent : Bool
deriving Repr, DecidableEq

def b2n (b : Bool) (k : Nat) : Nat := if b then k else 0

def credit (e : Ev) : Nat :=
  b2n e.specActive 10 + b2n e.stableId 10 + b2n e.implTrace 15 + b2n e.litPos 20 +
  b2n e.litNeg 20 + b2n e.runtime 15 + b2n e.rust 10 + b2n e.provCurrent 10

structure Req where
  w : Nat            -- weighted obligation: base weight × multiplier
  ev : Ev
  must : Bool        -- MUST or MUST NOT
  security : Bool
  manual : Bool      -- manual evidence for a security boundary
  ambiguous : Bool
  pen : Nat          -- total penalty, as a positive number of cc

/-- A cap applies when `c` holds; otherwise there is none (110 is the largest possible credit). -/
def capIf (c : Bool) (k : Nat) : Nat := if c then k else 110

def cap (r : Req) : Nat :=
  min (capIf (!r.ev.litPos && !r.ev.litNeg) 50) <|
  min (capIf (r.must && !r.ev.litNeg) 70) <|
  min (capIf (r.security && !r.ev.runtime && !r.manual) 80) <|
  min (capIf (!r.ev.provCurrent) 85) (capIf r.ambiguous 40)

/-- Requirement score in hundredths of a cc: clamped to `[0, 100 * w]`. -/
def cc100 (r : Req) : Nat := min (100 * r.w) (r.w * min (credit r.ev) (cap r) - 100 * r.pen)

def allEv : Ev := ⟨true, true, true, true, true, true, true, true⟩

/-- FOUND BY LEAN: the eight reported credits add up to 1.10, not 1.00 (my first statement,
`credit allEv = 100`, was refuted by `decide`). So the upper clamp is doing real work. -/
theorem credit_all : credit allEv = 110 := by decide

theorem b2n_le (b : Bool) (k : Nat) : b2n b k ≤ k := by cases b <;> simp [b2n]

theorem credit_le (e : Ev) : credit e ≤ 110 := by
  have h1 := b2n_le e.specActive 10; have h2 := b2n_le e.stableId 10
  have h3 := b2n_le e.implTrace 15; have h4 := b2n_le e.litPos 20
  have h5 := b2n_le e.litNeg 20; have h6 := b2n_le e.runtime 15
  have h7 := b2n_le e.rust 10; have h8 := b2n_le e.provCurrent 10
  unfold credit; omega

/-- R1. The clamp holds: a requirement never scores above its weight (or below 0). -/
theorem cc100_le (r : Req) : cc100 r ≤ 100 * r.w := Nat.min_le_left _ _

/-- R2. With weight, capped credit fraction and penalty order fixed, more capped credit and no
more penalty never lowers the score. -/
theorem cc100_mono (w c c' p p' : Nat) (hc : c ≤ c') (hp : p' ≤ p) :
    min (100 * w) (w * c - 100 * p) ≤ min (100 * w) (w * c' - 100 * p') := by
  have := Nat.mul_le_mul_left w hc
  omega

/-- R3. Because the credits total 1.10, a requirement reaches its full weight with 0.10 of
evidence missing: here with no `rust_relevance`, and equally with no `spec_active` or no
`stable_id`. Full marks do not mean full evidence. -/
theorem full_without_full_evidence :
    cc100 ⟨180, { allEv with rust := false }, true, true, false, false, 0⟩ = 100 * 180 ∧
    cc100 ⟨180, { allEv with specActive := false }, true, true, false, false, 0⟩ = 100 * 180 ∧
    cc100 ⟨180, { allEv with stableId := false }, true, true, false, false, 0⟩ = 100 * 180 := by decide

/-- R3b. For the same reason the first 10 cc of penalty on a 100 cc requirement cost nothing.
This one depends on the formula being applied as reported, with no cap at 1.00 before the
penalty is added: with such a cap `decide` refutes it. -/
theorem penalty_absorbed :
    cc100 ⟨100, allEv, true, false, false, false, 10⟩ = cc100 ⟨100, allEv, true, false, false, false, 0⟩ := by
  decide

/-- R4. Layer mismatch. A MUST with every credit except a negative litmus and a runtime trace is
`PositivelyTested`, which `score-checks` counts as 100 % of its weight; the rollup gives 70 %
(credit 0.75, capped at 0.70 for a MUST with no negative case). -/
example : cc100 ⟨100, ⟨true, true, true, true, false, false, true, true⟩, true, false, false, false, 0⟩
    = 70 * 100 := by decide

/-- R5. The clamp hides penalty size: on a 20 cc requirement (`should` × `internal_helper`)
`metric_gaming_suspected` (-120) costs the same as a 22 cc penalty, and the same as having no evidence. -/
theorem clamp_hides_penalty :
    cc100 ⟨20, allEv, false, false, false, false, 120⟩ = 0 ∧
    cc100 ⟨20, allEv, false, false, false, false, 22⟩ = 0 ∧
    cc100 ⟨20, ⟨false, false, false, false, false, false, false, false⟩, false, false, false, false, 0⟩ = 0 := by
  decide

/-- R6. New evidence can lower the score when it brings a penalty with it: a positive litmus
adds 0.20 × 100 = 20 cc, and if it is flaky (-80) the requirement drops from 35 cc to 0. -/
theorem evidence_with_penalty_lowers :
    cc100 ⟨100, ⟨true, true, true, false, false, false, false, false⟩, false, false, false, false, 0⟩ = 3500 ∧
    cc100 ⟨100, ⟨true, true, true, true, false, false, false, false⟩, false, false, false, false, 80⟩ = 0 := by
  decide

/-- R7. A penalty is in absolute cc and a credit is a fraction of the weight, so the same
penalty erases a light requirement and only dents a heavy one. -/
example :
    cc100 ⟨20, allEv, false, false, false, false, 50⟩ = 0 ∧
    cc100 ⟨180, allEv, false, false, false, false, 50⟩ = 14800 := by decide

/-! ## 6. Refinement: the rule proposed for grading a proof skeleton

Splitting an open lemma into sub-lemmas that share its weight changes neither the score nor the
denominator, and closing all of them earns exactly what closing the lemma would have. So a
split by itself earns nothing. (It does NOT follow that closing some of the pieces is fair
credit: the pieces need not be equally hard.) -/

def wts : List Ob → Nat
  | [] => 0
  | o :: os => o.weight + wts os

theorem den_append : ∀ a b : List Ob, den (a ++ b) = den a + den b
  | [], b => by simp [den]
  | o :: os, b => by simp [den, den_append os b]; omega

theorem earned_append : ∀ a b : List Ob, earned (a ++ b) = earned a + earned b
  | [], b => by simp [earned]
  | o :: os, b => by simp [earned, earned_append os b]; omega

theorem den_live : ∀ cs : List Ob, (∀ o ∈ cs, o.tomb = false) → den cs = wts cs
  | [], _ => rfl
  | o :: os, h => by
    have ih := den_live os (fun p hp => h p (by simp [hp]))
    simp [den, wts, Ob.live, h o (by simp), ih]

theorem earned_none : ∀ cs : List Ob, (∀ o ∈ cs, o.earns = false) → earned cs = 0
  | [], _ => rfl
  | o :: os, h => by
    simp [earned, h o (by simp), earned_none os (fun p hp => h p (by simp [hp]))]

theorem earned_all : ∀ cs : List Ob, (∀ o ∈ cs, o.earns = true) → earned cs = wts cs
  | [], _ => rfl
  | o :: os, h => by
    simp [earned, wts, h o (by simp), earned_all os (fun p hp => h p (by simp [hp]))]

/-- Replacing an open obligation by open pieces of the same total weight changes nothing. -/
theorem split_invariant (a b cs : List Ob) (o : Ob) (ho : o.tomb = false) (hopen : o.earns = false)
    (hlive : ∀ c ∈ cs, c.tomb = false) (hcs : ∀ c ∈ cs, c.earns = false) (hw : wts cs = o.weight) :
    den (a ++ cs ++ b) = den (a ++ o :: b) ∧ earned (a ++ cs ++ b) = earned (a ++ o :: b) := by
  simp [den_append, earned_append, den, earned, Ob.live, ho, hopen, den_live cs hlive,
    earned_none cs hcs, hw]

/-- Closing every piece earns exactly the weight of the lemma that was split. -/
theorem split_closed (a b cs : List Ob) (o : Ob) (hcs : ∀ c ∈ cs, c.earns = true)
    (hw : wts cs = o.weight) :
    earned (a ++ cs ++ b) = earned a + o.weight + earned b := by
  simp [earned_append, earned_all cs hcs, hw]; omega

end CentiColon

#print axioms CentiColon.earned_le_den
#print axioms CentiColon.earned_add_residual
#print axioms CentiColon.earned_upgrade
#print axioms CentiColon.fix_never_lowers
#print axioms CentiColon.add_unearned_not_higher
#print axioms CentiColon.add_earned_not_lower
#print axioms CentiColon.full_iff
#print axioms CentiColon.full_with_a_failure
#print axioms CentiColon.denominator_changes_regime_monotone
#print axioms CentiColon.exact_below_2_64
#print axioms CentiColon.earned_gt_den_64
#print axioms CentiColon.sum_identity_fails_64
#print axioms CentiColon.fix_lowers_64
#print axioms CentiColon.all_fail_no_residual_64
#print axioms CentiColon.fold_nodup
#print axioms CentiColon.duplicate_hides_failure
#print axioms CentiColon.order_matters
#print axioms CentiColon.failing_line_raises_earned
#print axioms CentiColon.failing_line_raises_percentage
#print axioms CentiColon.credit_all
#print axioms CentiColon.credit_le
#print axioms CentiColon.cc100_le
#print axioms CentiColon.full_without_full_evidence
#print axioms CentiColon.penalty_absorbed
#print axioms CentiColon.cc100_mono
#print axioms CentiColon.clamp_hides_penalty
#print axioms CentiColon.evidence_with_penalty_lowers
#print axioms CentiColon.split_invariant
#print axioms CentiColon.split_closed
#print axioms CentiColon.failing_obligation_raises_percentage_64
```

## Appendix B. Axioms

Output of the `#print axioms` lines, complete. No theorem uses `sorryAx` or any axiom beyond
`propext`, `Classical.choice` and `Quot.sound`. The counterexamples use none: they are checked
by kernel computation (`decide`).

```
'CentiColon.earned_le_den' depends on axioms: [propext, Classical.choice, Quot.sound]
'CentiColon.earned_add_residual' depends on axioms: [propext, Classical.choice, Quot.sound]
'CentiColon.earned_upgrade' depends on axioms: [propext, Classical.choice, Quot.sound]
'CentiColon.fix_never_lowers' depends on axioms: [propext, Classical.choice, Quot.sound]
'CentiColon.add_unearned_not_higher' depends on axioms: [propext]
'CentiColon.add_earned_not_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'CentiColon.full_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'CentiColon.full_with_a_failure' does not depend on any axioms
'CentiColon.denominator_changes_regime_monotone' does not depend on any axioms
'CentiColon.exact_below_2_64' depends on axioms: [propext, Classical.choice, Quot.sound]
'CentiColon.earned_gt_den_64' does not depend on any axioms
'CentiColon.sum_identity_fails_64' does not depend on any axioms
'CentiColon.fix_lowers_64' does not depend on any axioms
'CentiColon.all_fail_no_residual_64' does not depend on any axioms
'CentiColon.fold_nodup' depends on axioms: [propext, Classical.choice, Quot.sound]
'CentiColon.duplicate_hides_failure' does not depend on any axioms
'CentiColon.order_matters' does not depend on any axioms
'CentiColon.failing_line_raises_earned' does not depend on any axioms
'CentiColon.failing_line_raises_percentage' does not depend on any axioms
'CentiColon.credit_all' does not depend on any axioms
'CentiColon.credit_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'CentiColon.cc100_le' depends on axioms: [propext]
'CentiColon.full_without_full_evidence' does not depend on any axioms
'CentiColon.penalty_absorbed' does not depend on any axioms
'CentiColon.cc100_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'CentiColon.clamp_hides_penalty' does not depend on any axioms
'CentiColon.evidence_with_penalty_lowers' does not depend on any axioms
'CentiColon.split_invariant' depends on axioms: [propext, Classical.choice, Quot.sound]
'CentiColon.split_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
'CentiColon.failing_obligation_raises_percentage_64' does not depend on any axioms
```

## Appendix C. The differential test

`lua difftest.lua <cases> <seed> CentiColon.lean > Diff.lean`, then `lake env lean Diff.lean`.
It writes the model followed by one `example` per random input, whose right-hand side is what
the binary printed. Run twice with 400 cases (seeds 20261220 and 7): Lean accepted both files
with no output.

```lua
-- Differential test: random inputs through the binary, turned into Lean `example`s about the model.
--   lua difftest.lua <n> <seed> > Diff.lean   (then: lake env lean Diff.lean, after CentiColon is inlined)
local n, seed = tonumber(arg[1]), tonumber(arg[2])
math.randomseed(seed)
local W = { "0", "1", "2", "3", "7", "100", "9223372036854775807", "9223372036854775808",
  "18446744073709551614", "18446744073709551615" }
local ST = { "pass", "fail", "pass", "fail", "maybe" }
local src = io.open(arg[3]):read("a"):gsub("\n#print axioms[^\n]*", "")
print(src)
print("namespace CentiColon")
for case = 1, n do
  local lines, lean = {}, {}
  for _ = 1, math.random(0, 6) do
    local id, w, st = math.random(0, 3), W[math.random(#W)], ST[math.random(#ST)]
    lines[#lines + 1] = ("i%d %s %s"):format(id, w, st)
    lean[#lean + 1] = ("⟨%d, %s, %s⟩"):format(id, w, st == "pass" and "true" or "false")
  end
  local tmp = os.tmpname()
  local f = io.open(tmp, "w"); f:write(table.concat(lines, "\n"), #lines > 0 and "\n" or ""); f:close()
  local p = io.popen("tillandsias-plan score-checks < " .. tmp); local out = p:read("a"); p:close(); os.remove(tmp)
  local e, d, r, g = out:match('"earned":(%d+),"denominator":(%d+),"residual":(%d+),"regime":"(%a+)"')
  assert(e and g == "monotone", "unexpected output: " .. out)
  print(("example : score [%s] = (%s, %s, %s) := by decide"):format(table.concat(lean, ", "), e, d, r))
end
print("end CentiColon")
```
