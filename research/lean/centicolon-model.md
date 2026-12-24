# CentiCOLON: the informal model, its findings and its shortcomings

Status: source document for a formalizer, 2026-12-23. Nothing is built. The target is one core-Lean module,
`lean/CentiColon/Core.lean` (no Mathlib), a sibling of `lean/CentiLean/Core.lean`. It has its own types and
reuses nothing from CentiLean.

Operator direction, 2026-12-23: write CentiCOLON in Lean and formalize "our findings, and our shortcomings",
as the CentiLEAN page does.

## 0. Summary

- **CentiColon is a count of named work that is still open.** The Tillandsias repository says so itself: it
  "measures auditable obligation closure, not confidence, effort, or proof of correctness".
- **Three different objects carry the name** (A1). Only two are code. The richest one, with fractional credits,
  caps and penalties, exists only as YAML.
- **What Lean can prove is arithmetic and order**: bounds, `earned + residual = denominator`, monotonicity inside
  a fixed set of obligations, and that the refinement step never lowers anything.
- **What Lean can refute is larger**: eleven naive claims fail on states of two to five obligations (part B), and
  the score moves when obligations are split or merged with no work done (C4).
- **What Lean cannot show is the part that matters most**: that an obligation means what the spec meant, and
  that the producer of a verdict ran and told the truth. These enter only as named hypotheses (part C).

## 1. How to read this

- **Repo** means the Tillandsias repository at the commit read on 2026-12-23. Citations are a path and a symbol
  or YAML key, never a line number.
- **Read** means I opened that file. **Derived** means I concluded it from code I read and did not run it.
  Nothing here was executed: no scorer, no grader, no test.
- **AMBIGUOUS** marks a place where the repo supports more than one reading. Each has a label (A1 to A11) and
  becomes a named choice in Lean: a parameter, or two definitions with a counterexample between them.
- **PROVABLE** means a theorem or a compiled counterexample inside the model. **OUTSIDE THE MODEL** means an
  assumption about the world; it must appear as an explicit hypothesis wherever a theorem uses it.
- A counterexample is written as an `example` that states the naive claim is false on a named small state, as
  CentiLean does. Every state is finite data, so `decide` should close it.
- The incidents of part B come from the project's own working notes. They are retold without names, places or
  identifiers; only the shape of each lesson is kept.

## 2. Part A: the model

### 2.1 What the repo says, in its own words

| Term | Statement | Where (Repo) |
|---|---|---|
| Obligation | "A named, auditable requirement, invariant, litmus signal, trace signal, provenance binding, or environment assumption with a stable ID" | `methodology/math-foundations.yaml`, `formal_objects.obligation` |
| Obligation state | Seven values "ordered from least evidence to strongest local evidence": absent, declared, traced, positively_tested, negatively_tested, runtime_observed, evidence_bundled | same file, `obligation_state`; `crates/tillandsias-plan/src/obligation.rs`, `ObligationState` |
| Spec state | "Product lattice of all obligation states for one spec, plus explicit uncertainty events and bounded-exception flags" | same file, `spec_state`; `obligation.rs`, `SpecState` |
| Score | "A bounded ranking function from spec_state to earned CentiColons, with a separately reported denominator and residual. It is monotone only for evidence transitions that preserve obligation IDs and do not introduce penalties, ambiguity, or denominator scope changes" | same file, `centicolon_function`; `obligation.rs`, `centicolon_function` |
| Residual | `residual_cc = obligation_budget_cc - final_earned_cc` | `methodology/litmus-centicolon-wiring.yaml`, `residual_obligation_tracking` |
| Fixed point | "A fully closed spec can be treated as a fixed point of the local refinement operator: applying validation and semantic distillation yields no new obligations, penalties, or uncertainty events" | `math-foundations.yaml`, claim `math.fixpoint.convergence-target@v1` |
| Its limit | "Fixed point means stable under known validators, not complete relative to unknown future requirements" | same claim, `limits` |
| Unknown event | "Structured intake record for observations the current methodology did not predict"; "the escape hatch that prevents the model from confusing current completeness with absolute truth" | `methodology/philosophy.yaml`, `layers` and `math_foundations.unknown_events`; `methodology/event/index.yaml` |
| Not a probability | "Evidence bundles and CentiColon scores should not be interpreted as probabilities" | `math-foundations.yaml`, claim `math.evidence.uncertainty-not-probability@v1` |
| No contraction | "The methodology does not currently claim Banach-style contraction" | same file, claim `math.metric.contraction-not-claimed@v1` |
| Evidence is not proof | "Traceability, version matching, litmus success, and CRDT metadata convergence are evidence. They are not proof of semantic correctness by themselves" | `philosophy.yaml`, `evidence_boundaries.principle` |

### 2.2 Where the score is computed (Read)

| Scorer | Unit of obligation | State used | Formula | Standing |
|---|---|---|---|---|
| S1, the YAML rollup: `methodology/proximity.yaml`, `rollup` | requirement, invariant, signal, each with a base weight (MUST 100, invariant 120, ...) and multipliers | eight evidence credits adding up to 1.00, six cap rules, sixteen named penalties | `requirement_cc = weighted_obligation * earned_credit + penalties bounded to [0, weighted_obligation]` | Not implemented. `litmus-centicolon-wiring.yaml`, `note_on_calculation`, says the CLI meant to compute it "was never built" |
| S2, the threshold sum: `obligation.rs`, `centicolon_function`, fed by `score_checks` | one CI check, as a line `<id> <weight> <pass|fail>` written by `scripts/local-ci.sh`, `write_convergence_artifacts` | a pass sets `PositivelyTested`; a fail leaves `Absent` | `earned` = sum of weights of obligations at or above their bar `earned_at`; `denominator` = sum of all weights not tombstoned; `residual = denominator - earned` | Code. Feeds the signature log |
| S3, the grader: `scripts/lua/centicolon-extract.lua`, `centicolon-grade-static.lua`, `centicolon-grade-observed.lua`, run by `centicolon-grade.lua` | one `#### Scenario:` under a `### Requirement:` that carries a `req-id`; invariants counted separately | declared, traced, positively_tested only | `R = denominator - satisfied`, every obligation weighing 1 | Code. Advisory: `check-centicolon-ratchet.lua` prints an R line and compares it with a snapshot kept on that machine |

The module doc of `obligation.rs` says of S2's predecessor that it was "a DIFFERENT object under the same name".
That is still true of S1, S2 and S3 taken together.

### 2.3 The finite model the formalizer should type

All carriers are finite and have decidable equality. Signatures only show shapes.

```lean
inductive Status | open | closed | couldNotRun | refuted          -- what the ledger shows
inductive Verdict | ok | violation | couldNotRun | skip           -- what one run of a check says
inductive Rung | absent | declared | traced | positivelyTested
               | negativelyTested | runtimeObserved | evidenceBundled   -- the repo's chain

structure Ob where
  id : Nat
  weight : Nat          -- cc; S3 is the case weight = 1
  status : Status
abbrev State := List Ob -- one spec; a project is a List State
```

**D1. Obligation, state.** A state is a list of `Ob`. Invariant `WF s`: ids are pairwise distinct and every
weight is positive. Both are refusals in the repo, not assumptions: `obligation.rs`, `Unscored::DuplicateId`
("a pass on one line would hide a failure on the other") and `Unscored::ZeroWeight` ("its failure would not
show in the score"). The empty list is a third refusal, `Unscored::NoChecks`; see B5.

**D2. Status from a run.** `settle : Option Verdict → Status` maps `some ok ↦ closed`, `some violation ↦
refuted`, `some couldNotRun ↦ couldNotRun`, `some skip ↦ open`, `none ↦ open`. Only `ok` closes. A6 and A7
record where the repo disagrees with itself about `skip`, `violation` and the spelling of the vocabulary.

**D3. Score.** `earned s` = sum of `weight` over obligations with `status = closed`. `denom s` = sum of all
weights. `residual s = denom s - earned s`. `R s` = number of obligations not closed (S3). The triple is
reported together; `obligation.rs`, `Score`, says a single number "hides whether 40 means 40 of 50 or 40 of 4000".

**D4. Order.** `open`, `couldNotRun` and `refuted` are all "not closed" for the score. For the order used by
monotonicity, take `s ≤ s'` when the two lists have the same ids and weights and every obligation closed in `s`
is closed in `s'`. This is a partial order: two states that each close a different obligation are incomparable
(`obligation.rs`, `impl PartialOrd for SpecState`, returns `None`, and says a partial order "that silently
totalises" would make monotonicity vacuous).

**D5. The seven rungs (second layer).** `RungState := List (Nat × Nat × Rung × Rung)`: id, weight, bar, current
rung. `toStatus` gives `closed` when `bar ≤ rung`. This is S2: the bar is `Weights.earned_at`, and "a state ABOVE
the bar still earns". All theorems of the first layer should lift through `toStatus`. See A3 for whether the
chain is the right order at all.

**D6. Refinement step.** A rule is data: `structure Rule where target : Nat; needs : List Nat; forbids : List
Nat`. It applies to `s` when every id in `needs` is closed in `s` and no id in `forbids` is. `step rules s`
closes the target of every rule that applies, all read from the same old `s` (Read: `obligation.rs`,
`Refiner::step` tests `(rule.applies)(state)` on the input state and writes into a copy). `refine n rules s`
iterates `step` at most `n` times and returns the state with `fixed` or `unstable`. The repo's rule predicate is
an arbitrary function (`Rule.applies: fn(&SpecState) -> bool`), and the comment there explains why: a fixed
evidence map would make every property hold "BY CONSTRUCTION". `forbids` is the smallest data form that keeps
that freedom. The repo's `n` is the constant 64.

**D7. Fixed point, closed.** `Fixed rules s` is `step rules s = s`. `FullyClosed s` is `residual s = 0`. These
are different properties (C7).

**D8. Tombstone and scope.** A tombstoned obligation leaves both `earned` and `denom` (`obligation.rs`,
`centicolon_function`: "out of the numerator AND the denominator"), its successor starts open with nothing
carried (`SpecState::tombstone`: "NO CARRY"), and the score is then labelled `Regime::Broken`. Model: `tombstone
i s` removes id `i`; `Comparable s s'` holds when ids and weights agree. Every monotonicity theorem takes
`Comparable` as a hypothesis.

**D9. Evidence log.** A run record is `structure Rec where check : Nat; digest : Nat; verdict : Verdict; time :
Nat`. The status of an obligation is `settle` of the latest record whose digest equals the current digest of its
check file. Read in `centicolon-grade-observed.lua`: "A record for other bytes counts for nothing; a later
`fail` for the same bytes un-earns it; a `skip` earns nothing", and across platforms "the worst reason stands".

**D10. Unknown-event intake.** An event is `structure Event where id : Nat; delta : Delta; status :
EventStatus`, with `Delta` = none, low, medium, high and `EventStatus` = open, triaged, distilled, superseded,
closed (`methodology/event/index.yaml`, `status_values`, `uncertainty_delta.allowed_values`). `intake e s`
appends a new open obligation with a fresh id. The repo's rule: closing an event "requires preserving the learned
distinction in the smallest durable artifact that prevents recurrence" (`semantic_distillation.rule`). So in the
model an event may leave `open` only together with a state change. A11 covers what the event does to the score.

### 2.4 AMBIGUOUS

| | What is unclear | Competing readings | Where (Repo) |
|---|---|---|---|
| A1 | Which function is "the CentiColon score" | S1 fractional credit with caps and penalties; S2 weighted threshold sum over CI checks; S3 unweighted count of scenarios | 2.2 above |
| A2 | What one obligation is | Six kinds of artifact (`math-foundations.yaml`); one scenario per requirement (`centicolon-extract.lua`, "THE UNIT"); one CI check (`score_checks`) | as cited |
| A3 | Whether evidence is a chain | A total order of seven rungs (`ObligationState`: "DECLARATION ORDER IS THE ORDER"); or independent kinds that add, each with its own credit, where a runtime trace without a negative test is a legal state (`proximity.yaml`, `earning_rules.evidence_credit`). The chain cannot represent that state; the additive reading is a powerset, not a chain | as cited |
| A4 | What "closed" means | At or above a per-obligation bar (S2); credit 1.00 (S1); positively_tested (S3); `residual = 0` for a "fully closed spec" (`philosophy.yaml`, `fixed_points`). A fifth sense, the plan ledger's ladder implemented < completed < verified < done, is a different object (`crates/tillandsias-plan/src/fragments.rs`, `status_entry_wins`) | as cited |
| A5 | The S1 formula | Whether caps apply before or after penalties; penalties are absolute cc (for example -70) while credits are fractions and caps are percentages; `spec_score` is written as a ratio while the dashboard reports sums | `proximity.yaml`, `rollup`, `cap_rules`, `penalties` |
| A6 | The unit | "One hundredth of a normalized spec-obligation closure point" (`proximity.yaml`, `unit.definition`); "A residual of 100cc means 100 named, auditable obligations remain open" (`litmus-centicolon-wiring.yaml`, `interpretation`); a MUST requirement weighs 100, so 100 cc is one obligation (`base_weights`) | as cited |
| A7 | `skip` and could-not-run | "Signal skipped (preconditions unmet). Does not affect score" (`litmus-centicolon-wiring.yaml`, `signal_result_types`, which has only pass, fail, skip); in S3 a skip earns nothing and the obligation stays in the denominator, so it does lower the percentage; the litmus rule lists "ok:/refused:/blocked:/could_not_run/skip" (`methodology/litmus.yaml`, `litmus_command_authoring.rule`); the grader prints `ok`, `skip`, `blocked`, `unmeasured` (`centicolon-grade.lua`, header) | as cited |
| A8 | What a failure costs | "Earns no credit, incurs penalty" (wiring); S3: no penalty, the latest fail un-earns; S2: the weight moves to the residual | as cited |
| A9 | Domain of the refinement operator | A step that only raises states over a fixed id set (`Refiner`); or one that may also add "new obligations, penalties, or uncertainty events" (`math.fixpoint.convergence-target@v1`). Idempotence is asked of the second and implemented for the first | as cited |
| A10 | Who detects a scope change | `centicolon_function` sees one state and reports `Broken` only for a tombstone; an added obligation changes the denominator and is invisible to it. The ratchet compares two snapshots and names `scope-added`, `retired`, `lost` (`check-centicolon-ratchet.lua`), for S3 only | as cited |
| A11 | What an unknown event does to the score | A penalty `open_high_uncertainty_event: -60` with no stated scope (per spec, per project); a gate `scores_above_95_percent_require_no_open_high_uncertainty_events`; both key on `high` only; neither is read by S2 or S3 | `proximity.yaml`, `penalties`, `anti_gaming.rules` |

Recommended defaults for the first module: A1 = S2 with S3 as the unit-weight case; A2 = abstract ids; A3 =
status layer first, chain as D5, the powerset reading as one counterexample; A4 = `status = closed`; A7 = D2;
A8 = no penalty; A9 = fixed id set, with `intake` as a separate operation; A5 and A6 left out and listed as not
modelled.

### 2.5 What should be provable about the model

| Name | Statement | Note |
|---|---|---|
| `earned_le_denom` | `earned s ≤ denom s` | The repo's `earned_cc_is_bounded_between_zero_and_total_cc` |
| `residual_add_earned` | `residual s + earned s = denom s` | Its `residual_cc_equals_total_cc_minus_earned_cc` |
| `earned_mono` | `Comparable s s' → s ≤ s' → earned s ≤ earned s'` and `residual s' ≤ residual s` | Holds by construction of D4; say so |
| `fullyClosed_iff` | `WF s → (residual s = 0 ↔ every status is closed)` | Needs positive weights; fails without them (the `ZeroWeight` refusal) |
| `step_inflationary` | `s ≤ step rules s` | By construction: a rule only closes |
| `step_mono` | With every `forbids` empty: `s ≤ s' → step rules s ≤ step rules s'` | Fails with `forbids` (C8) |
| `refine_reaches_fixed` | `refine (length s) rules s` returns `fixed` | The bound is the number of obligations, not a constant (C7) |
| `closed_is_fixed_for_score` | `FullyClosed s → earned (step rules s) = earned s` | The true half of "a fully closed spec is a fixed point" |
| `intake_scope` | `denom (intake e s) > denom s`, `earned` unchanged, and `¬ Comparable s (intake e s)` | Intake always leaves the monotone regime |
| `tombstone_no_carry` | Removing a closed obligation and adding its successor open cannot raise `earned` | D8 |
| `deterministic` | The score is a function of the state | True by typing. The repo's `same_frozen_state_same_router_same_weights_same_score` is about the inputs being the same, which is outside the model |

## 3. Part B: findings, as candidate theorems

Each finding has: the naive claim; the smallest state where it fails; the corrected claim; the Lean shape; what
it needs from the model. The world enters as a finite type `World` (two to four values are enough), a property
`P : World → Bool` per obligation, and a check `c : World → Option Verdict`, where `none` means it did not run.

### B1. A passing gate does not show that the property holds; a check that did not run did not pass

- **Incident.** In one night, five instruments reported success while measuring nothing: a readiness probe, a
  coverage count of zero for covered work, a writer that printed "written" after writing nothing. All had passed
  their gates. Separately, four checks that never executed printed the same zero as a check that ran and found
  nothing. And a check was declared "wired into nothing" from a search for its name, while it was at that
  moment refusing someone's work.
- **Naive claim.** `status = closed → P w`. And: no recorded failure means the check passed.
- **Counterexample.** Two obligations, both closed, `earned = denom`. In the world, the second property is
  false: its check reads a field the property does not depend on. A third obligation whose check returned
  `none` and was folded as closed by a rule "not failed is passed".
- **Corrected claim.** `Sound c P → c w = some ok → P w`, where `Sound c P := ∀ w, c w = some ok → P w` is a
  hypothesis. And `settle none = open`: an unrun check closes nothing.
- **Shape.** One theorem with `Sound` as hypothesis; one `example` exhibiting `c`, `P`, `w` with `c w = some ok`
  and `P w = false`; one `example` that the fold "closed unless violation" closes an unrun obligation.
- **Needs.** `World`, `Sound`, D2. Whether a check is live is read from a record that it ran (D9), never from
  the list of rules: an `example` where a rule exists and the log has no record for it.

### B2. A criterion that the unfixed state satisfies carries no information

- **Incident.** An exit criterion was ratified and then measured against the code before the fix: it passed
  eight times out of eight. A mutation test stayed green three ways: the mutation was applied to code the run
  never reached; the test's own precondition keyed on the text the mutation removed, so the test refused to run
  and printed nothing; and the guard matched the wrong evidence.
- **Naive claim.** If the check is `ok` after the fix, the fix worked.
- **Counterexample.** Worlds `pre` and `post`, one obligation, `c pre = c post = some ok`. A second obligation
  whose check returns `none` in the mutated world, read as "no failure".
- **Corrected claim.** Call `c` discriminating for `(bad, good)` when `c bad ≠ some ok` and `c good = some ok`.
  Only a discriminating check separates the two. And: `(∀ w, c w = some ok) → (∃ w, P w = false) → ¬ Sound c P`.
  A check that cannot fail is unsound for every property that can.
- **Shape.** The theorem above; an `example` for the non-discriminating criterion; an `example` where the
  mutated world gives `none`, and a lemma that `none` is not evidence of survival (`settle none ≠ refuted` and
  `settle none ≠ closed`).
- **Needs.** `World` with at least `pre`, `post`, `mutated`; D2.

### B3. A control must not be derived from its treatment

- **Incident.** Three baselines in one day shared state with what they were a baseline for. One "before" number
  was measured on a tree that already carried the change: it read about fifty times smaller than the true one
  and was nearly recorded.
- **Naive claim.** `report = measure control - measure treated` shows the effect of the treatment.
- **Counterexample.** `measure pre = 200`, `measure post = 5`. A control built as `g post` gives a report of 0
  or 5, never 195.
- **Corrected claim.** If `control = g treated` for some function `g`, then the report does not depend on the
  state before: `∀ pre pre', report pre' post = report pre post`. A value that cannot vary with `pre` says
  nothing about `pre`.
- **Shape.** One theorem (by `rfl` once stated; say that it holds by construction, as the review's F6 asks) and
  one `example` with the numbers.
- **Needs.** A measure `World → Nat`. Relevant to CentiColon because the ratchet's baseline is a snapshot file
  written by the same run that is compared against it on the next run (`check-centicolon-ratchet.lua`,
  `last.txt`).

### B4. Append-only ledgers and the order of merging

Three findings share one carrier: a ledger is a `List Entry` that only grows, and a reader folds it.

**B4a. The fold is by rank, not by time.**
- **Incident.** A stale "implemented" write, two days older than a "ready" on the trunk, was judged by hand to
  lose because it was older. The real fold ranks the closure ladder and lets a rung win over a working state
  whatever its time (`fragments.rs`, `status_entry_wins`: "you climb UP freely and move DOWN only through a
  `falsified` event").
- **Naive claim.** The status of a row is its entry with the latest time.
- **Counterexample.** Entries `(time 1, implemented)` and `(time 2, ready)`. Latest-wins gives `ready`; the rank
  fold gives `implemented`.
- **Corrected claim.** On entries without `falsified`, the fold is the maximum of ranks, so it does not depend
  on arrival order: `fold (l₁ ++ l₂) = fold (l₂ ++ l₁)`, and it is idempotent. Consequence, to state and not
  hide: an old wrong "done" also wins, on every replica, until someone writes a falsification.
- **Shape.** Two theorems (commutative, idempotent) and the `example`. With `falsified` entries the fold needs
  times again; whether order-independence survives is not settled by what I read and should be a named open
  choice.

**B4b. A field that cannot be rewritten outlives its own disproof.**
- **Incident.** A row's title explained a failure by a cause its author then disproved by measurement. The
  corrections went into the row's events. The title still states the disproved cause.
- **Naive claim.** A reader of the ledger sees the current truth.
- **Counterexample.** `structure Row where title : Claim; events : List Entry`. One row, title `X`, events
  `[disproves X]`. `headline row = X`.
- **Corrected claim.** `headline (append e row) = headline row` for every `e`: no event changes it. A reader
  defined as `view row := if some event supersedes the title then that event else title` does change.
- **Shape.** One theorem (by construction), one `example`, one theorem that `view` follows the last superseding
  event. CentiColon instance: `centicolon-signature.jsonl` is "immutable, append-only"
  (`litmus-centicolon-wiring.yaml`, `ci_metrics_output`); a record computed by a broken scorer stays in the trend.

**B4c. A conclusion outlives its corrected premise.**
- **Incident.** A mechanism was misdescribed, a remedy was recorded as unsafe on that basis, and a second party
  agreed. When the mechanism was corrected, neither re-derived the conclusion. It was wrong for months of
  shipped code.
- **Naive claim.** Correcting an entry corrects what follows from it.
- **Counterexample.** Three entries: premise `p = false-as-recorded`, conclusion `q` recorded true "because p",
  conclusion `r` recorded from `q`. Rewrite `p`. `q` and `r` are byte-for-byte unchanged.
- **Corrected claim.** With an explicit `deps : Nat → List Nat`, a function `stale` marks every entry reachable
  from the corrected one, and nothing else changes value. Without `deps` no function of the ledger can find them
  (two ledgers equal as data, different true dependencies).
- **Shape.** One `example` for the unchanged entries; one theorem that `stale` contains every transitive
  dependent (finite reachability on a list); one `example` that equal ledgers can need different retractions.

### B5. An empty population makes every universal claim true

- **Incident.** A guard that loops over a set and reports only on what it finds got greener as the set shrank;
  deleting the thing it guarded made it pass. Three test files printed totals smaller than the number of cases
  they ran. Separately, a count of "all the sites" was taken from a list cut at eight lines that printed exactly
  eight; the true count was nine.
- **Naive claim.** `all p s = true` means the population has property `p`. And: the length of what I listed is
  the size of the population.
- **Counterexample.** `s = []`: `all p [] = true` for every `p`, `residual [] = 0`, and the percentage is `0/0`.
  For truncation: a list of 9, `take 8` has length 8.
- **Corrected claim.** `guard n p s := length s = n && all p s`. Then `guard n p s = true → length s = n`, and for
  `n > 0` the guard fails on the empty list. For truncation: `length (take k l) < k → take k l = l`; when the
  length equals `k` nothing follows (two lists, same prefix, different lengths).
- **Shape.** Two theorems, two `example`s. Also `fullyClosed_iff` must carry `s ≠ []` or the statement "fully
  closed" is true of nothing at all.
- **Needs.** D1. The repo already refuses here: `Unscored::NoChecks` ("There was no check at all, which is not
  the same as none passing"), `blocked:centicolon-extract:zero-population` ("never ok:0"), and
  `unmeasured:centicolon-grade` when no requirement key resolved, "so R = denominator by construction".

### B6. Did not run, failed and could not run are three outcomes; could-not-run must not close

- **Incident.** A hook denied by exit code. Its caller's binary was too old to know the verb, exited with the
  same code, and the usage error was read as a verdict. The lesson recorded: "an exit code is shared by every
  failure mode of the callee".
- **Naive claim.** A two-valued reading is enough: exit code zero is a pass, or "no violation" is closure.
- **Counterexample.** Three obligations with verdicts `ok`, `couldNotRun`, `skip`. The fold "closed unless
  violation" gives `residual = 0`. The correct `settle` gives `R = 2`.
- **Corrected claim.** `closedCount s ≤ okCount log`: closure is bounded by the number of `ok` verdicts. And no
  function on exit codes recovers the verdict when the code map is not injective: for `code : Verdict → Nat`
  with `code a = code b` and `a ≠ b`, there is no `f` with `f ∘ code = id`.
- **Shape.** One theorem for the bound, one for non-injectivity, the `example`. Repo instance (Read):
  `centicolon-grade.lua` exits 0 for `ok:centicolon-grade:...` and also 0 for `skip:centicolon-grade:unmeasured`,
  and 1 for `blocked:`. A caller that reads only the status cannot tell a grade from the absence of one.
- **Needs.** D2 with all four verdicts kept apart, and `none`. A7 decides the spelling.

### B7. Three samples cannot tell a trend from a sawtooth

- **Incident.** A corpus that grows and is periodically compacted was sampled by two parties an hour apart. One
  concluded "nine times in three weeks" and extrapolated a slope nine times past its measured range. The other
  sampled three points on one rising limb and concluded "doubled in two weeks". Same data, both wrong.
- **Naive claim.** `k` increasing samples show growth.
- **Counterexample.** `line t = t` and `saw t = t % 4`. At `t = 1, 2, 3` they agree: 1, 2, 3. At `t = 5` they
  are 5 and 1.
- **Corrected claim.** For every period `p` and every set of sample times inside one period, `line` and `saw p`
  agree on all of them, so no function of the samples separates a bounded process from an unbounded one. If the
  samples contain two consecutive times across a reset, they differ.
- **Shape.** One theorem (agreement inside a period), one `example`, one theorem for the separating pair.
- **Needs.** Sequences `Nat → Nat`. CentiColon instance: the signature log is compacted (`proximity.yaml`,
  `history_compaction`), and the denominator resets at each scope change, so a rising percentage over a few
  records can be a limb.

### B8. A false instance does not falsify the claim

- **Incident.** A finding "the tool reports healthy during an outage" was withdrawn whole when its author found
  that their own outage had been a measurement error. Within the hour someone else produced a correct instance,
  and the mechanism was then confirmed in source. The first report had been right by coincidence.
- **Naive claim.** If the cited witness is wrong, the finding is wrong.
- **Counterexample.** Population `[a, b]`, `bad b = true`, `bad a = false`. The finding `∃ x ∈ [a, b], bad x` was
  filed citing `a`.
- **Corrected claim.** `¬ bad a` does not give `¬ ∃ x, bad x`. In ledger terms, retracting the witness moves the
  finding from `closed` to `open`, never to `refuted`; `refuted` needs `∀ x, ¬ bad x`, which on a finite
  population is a check of every element (and B5 applies to it).
- **Shape.** One `example` (the implication fails), one theorem (refutation of an existential needs the whole
  population). State the dual plainly: one false instance does refute a universal claim.
- **Needs.** The four-valued `Status` of 2.3: this is the one place `open` and `refuted` must not be merged.

## 4. Part C: what CentiColon does not give

| | Shortcoming | Verdict |
|---|---|---|
| C1 | It measures named residual obligations, not correctness; unknown unknowns are invisible | PROVABLE (by construction) |
| C2 | An obligation can be mis-specified | OUTSIDE THE MODEL; the hypothesis is `Sound` |
| C3 | Closure depends on the honesty of producers | OUTSIDE THE MODEL; the hypothesis is `Honest` |
| C4 | The score moves when obligations are split or merged, with no work | PROVABLE |
| C5 | It has no probabilistic meaning | PROVABLE as a counterexample; any positive reading is OUTSIDE |
| C6 | The bar turns seven rungs into one bit | PROVABLE |
| C7 | A fixed point is not closure; the iteration bound is a constant | PROVABLE (the second part Derived) |
| C8 | Monotonicity holds only inside a regime, and only for monotone rules | PROVABLE |
| C9 | Closure can be revoked by a later record or a changed file | PROVABLE |
| C10 | Unknown-event intake is not connected to any scorer | OUTSIDE THE MODEL (a fact about the repo) |
| C11 | The full S1 arithmetic is unbuilt and clamps hide what it loses | PROVABLE for the clamp; the rest is a repo fact |
| C12 | Requirement identity across edits is author judgement | OUTSIDE THE MODEL |

**C1. Named obligations only.** `earned`, `denom` and `R` are functions of `State`; no argument is the world.
So for every state and any two worlds the score is equal: true by typing, and the module should say it is
trivial. The content is the pair of worlds: all listed properties hold in both, and a property nobody listed
holds in one only. The repo agrees: a ranking function proves "progress relative to a chosen measure. A bad
measure can converge to the wrong target" (`math.ranking.centicolon-progress@v1`, `limits`).

**C2. Mis-specified obligations.** Nothing in the model relates a check to the sentence it was written for.
Every theorem that concludes `P w` needs `Sound c P`. An `example` shows a fully closed state with every `P`
false.

**C3. Honest producers.** A recorded verdict is a claim by the producer. `Honest log w` says every record equals
what the check returns in `w` and that the check was executed. The lesson behind it: a report of one's own
conduct "is an instrument reading, not a fact"; in the incident, an agent wrote that it had gated before pushing
in the same message whose timestamps showed the opposite order. Lean can show the dependence (drop `Honest`,
get a closed false obligation) and cannot discharge it. The grader narrows the gap and does not close it: a
record must name its spec and that spec's digest, and its own step must be in `passed_steps`, otherwise the
reason is `unmeasured-provenance` or `unmeasured-steps`, "never credit" (`centicolon-grade-observed.lua`,
`judge`). Those fields are still written by the producer.

**C4. Splitting and merging.** All under S2, weights as the repo assigns them (100 per MUST requirement):
- *Split a closed obligation.* `[A closed 100, B open 100]` is 100 of 200. Rewrite `A` as two requirements,
  both closed by the same test: 200 of 300. Residual cc is unchanged (100); the percentage went from 50 to 66.
  General theorem: `e < d → 0 < w → e * (d + w) < (e + w) * d`: adding any closed obligation raises the
  fraction strictly. So no positive-weight sum satisfies the repo's own rule
  `adding_trivial_requirements_must_not_inflate_project_score` (`proximity.yaml`, `anti_gaming.rules`); the
  rule can only be enforced by review.
- *Split an open obligation.* `B` into `B1`, `B2`, both open: residual goes from 100 to 200 and the percentage
  falls, with no change in the code. The same split under S3 moves `R` from 1 to 2. This is the direction the
  task named: the rank gets worse without new work. It is also the honest direction, and the repo recommends it
  (`minimax_validation.response_moves`: `split_overbroad_requirement_into_measurable_obligations`).
- *Merge open obligations.* Two open scenarios merged into one: `R` falls by 1, residual by 100, no work.
- *Residual against percentage.* Residual cc is invariant under splitting closed work and not under splitting
  open work; the percentage is invariant under neither. A theorem for the first, `example`s for the rest. This
  supports the repo's rule `do_not_report_percent_without_residual_cc` and shows residual alone is not safe either.

**C5. No probability.** Two populations of worlds with the same state and score: in one every property holds,
in the other none does. So no function from the score to a frequency is right on both. This is the same
construction as C1 and should be one `example`. A calibrated reading would need outcomes (escaped defects per
score band); the repo lists them as calibration inputs (`proximity.yaml`, `calibration.inputs`) and I found no
record that a calibration was run.

**C6. The bar.** Under D5 two obligations at `positivelyTested` and at `evidenceBundled` earn the same when
the bar is `positivelyTested`, and one at `traced` earns nothing. `score_checks` sets every bar to
`PositivelyTested` and writes only `Absent` or `PositivelyTested`, so four of the seven rungs are unreachable
through S2. `example`: two rung states, different in every component, equal score. A3 adds a second loss: a
state with a runtime trace and no negative test has no rung.

**C7. Fixed point and bound.** (i) `[A open]` with no rules is `Fixed` and has `residual > 0`. The repo says
this in prose (`philosophy.yaml`, `multi_version_convergence.statement`: non-increase "does not by itself prove
d_* = 0"); the slogan in `math_foundations.fixed_points` gives only the other direction. (ii) Derived, not run:
because `step` reads the old state for every rule, a chain of rules where rule `k+1` needs the target of rule
`k` closes one target per step. With 65 such rules, `Refiner::refine` with its constant `BOUND = 64` returns
`Unstable` for a rule set that does converge, and its doc says the result then "MUST NOT be treated as a fixed
point". In Lean: `refine 2` on a chain of three returns `unstable`, and `refine (length s)` always returns
`fixed`. Someone should run the 65-rule case in the repo before this is cited as a defect.

**C8. Monotonicity.** (i) With `forbids`: rule "close 2 when 1 is not closed". `s = [1 open, 2 open]`, `s' = [1
closed, 2 open]`, `s ≤ s'`, yet `step s` closes 2 and `step s'` does not: the results are incomparable. (ii)
`earned_mono` needs `Comparable`; after `intake` or `tombstone` the percentage can fall while more is closed.
(iii) A scorer that sees one state cannot know the denominator grew (A10): two histories, same final state, one
inside the regime and one not.

**C9. Revocable closure.** Under D9 the status is read from the latest matching record. Appending a `violation`
record for the same digest, or changing the digest, takes a closed obligation back to not closed. So `earned`
is not monotone in the log, only in the state order. `example`: log `[ok]` gives closed; `[ok, violation]`
gives refuted; `[ok]` with a new digest gives open. CentiLean has `proved_stable`; CentiColon has no such
theorem and should say so. This is by design: a test that goes red must cost something.

**C10. Intake is not wired.** Read on 2026-12-23 in `methodology/event/`: of 32 event files (the template
excluded), 16 are `distilled`, 11 are `triaged` and 3 are `open`; 2 carry `complete`, which is not one of the
five `status_values`. The triaged ones are dated May 2026. For example `027-cache-version-fresh-start-fix.yaml`
is `open` and names a spec that "does not exist". No file under `scripts/lua/` or the scorer crate reads that
directory, so neither the penalty nor the 95 percent gate of A11 can fire, and none of the open or triaged
events declares delta `high`, the only value the gate reads. In the model this is the statement that the score
does not depend on the event list unless `intake` is applied: true by typing. The honest sentence for the page:
the escape hatch exists as a register, and the score does not look at it.

**C11. The unbuilt arithmetic.** S1 has no implementation (2.2). Its evidence credits "added up to 1.10 until
2026-12-20" (`proximity.yaml`, comment at `evidence_credit`), so a fully evidenced requirement exceeded its own
weight before the clamp. The clamp to `[0, weight]` loses information in both directions: two requirements with
penalties of 70 and 120 against an earned 50 both read 0. `example` for each. Which order caps and penalties
apply in is A5.

**C12. Identity across edits.** Whether a reworded requirement keeps its id is "author-judgement-only"; the
guard checks that ids exist and are unique and "a refinement that should have been a new obligation passes the
guard exactly as a correct one does" (`proximity.yaml`, `requirement_identity_across_edits`). Keeping an id
across a change of meaning carries closed status onto a different obligation. The model can show the effect
(`tombstone_no_carry` against its opposite) and cannot decide which case an edit is.

Two more limits, stated without a theorem. The grader is advisory and its baseline is a file on one machine,
so two machines can hold different ratchets for the same commit. And the hard-won refusals this document
praises (zero population, zero weight, duplicate id, unmeasured) exist in S2 and S3 because each was first a
clean-looking wrong number; the model starts with them as invariants and so cannot show how they were missed.

## 5. Proposed module outline

`lean/CentiColon/Core.lean`, core Lean only. Header in the manner of CentiLean: what a theorem here is about (a
finite list of named obligations), and that nothing here shows any obligation is the right one.

```
 1. Status, verdicts, and what a run settles
 2. The state, its invariants, and the three numbers (earned, denominator, residual)
 3. Order, comparability, and monotonicity inside a regime
 4. The seven rungs and the bar
 5. The refinement step, fixed points, and the bound
 6. Scope: tombstones, added obligations, unknown-event intake
 7. The evidence log: latest record, digests, revocable closure
 8. Worlds, sound checks and honest producers (the hypotheses, named)
 9. Findings: green is not true; criteria with no teeth; controls
10. Findings: ledgers, rank folds, headlines, stale conclusions
11. Findings: empty populations, truncation, four verdicts, sawtooth, false instances
12. Shortcomings: the same score in different worlds; split and merge; the clamp
13. The choices left open (A1 to A11), each as a parameter or a pair of definitions
14. A small replay: one spec of five obligations through intake, a failed run and a tombstone
```

Rules for the formalizer, taken from the CentiLean review: mark every theorem that holds by construction; keep
each counterexample as an `example` with the word "fails" in its comment; no `sorry`, no `native_decide`, no new
axiom; print the axioms of each theorem.

## 6. Questions for the operator

1. **Which score is CentiColon?** The page must pick one of S1, S2, S3 (A1) or say there are three. The
   recommendation here is S2 with S3 as its unit-weight case, and S1 described as a design that was not built.
2. **Chain or independent kinds of evidence?** (A3) The code has a chain of seven; the weights describe kinds
   that add. They give different theorems. Which one is meant?
3. **Should unknown events touch the score?** Today they do not (C10). Options: leave the register separate and
   say so; or let an open event add an open obligation, which the model already supports as `intake`.
4. **May the page name the 65-rule case and the two off-vocabulary event statuses?** Both come from reading,
   not from a run. The first should be run in the Tillandsias repository before it is published as a defect.
5. **What does `skip` do?** (A7) "Does not affect score" and "earns nothing and stays in the denominator" are
   both written down. D2 takes the second.
6. **Is a replay wanted, and of what?** CentiLean replays real runs. The CentiColon equivalent would be a real
   sequence of signature records, which are generated locally and not committed; someone has to supply one.
