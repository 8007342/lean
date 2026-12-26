# Design: CentiLEAN, a measure for the search for a proof

Status: **repaired after a second independent review**, 2026-12-26 (`centilean-review.md`,
`centilean-review-v2.md`). A first small runtime is built (`scripts/centilean.lua`, wired into
`scripts/swarm.lua`; runtime repairs tracked in `openspec/changes/swarm-live-work/`). The model is
`lean/CentiLean/Core.lean` (2107 lines, core Lean only). It compiles with Lean 4.37.1
(`cd lean && lake env lean CentiLean/Core.lean`): exit code 0, no warnings, no `sorry`, no
`native_decide`, no new axiom; 109 theorems and 52 compiled examples (65 theorems printed with
`#print axioms`, each using at most `propext`, `Classical.choice` and `Quot.sound`). This file
follows `centicolons.md` (sections 7 and 8) and `ledger-core.md`, and changes neither.

## 0. Summary

- **CentiLEAN is a record of a search, in counts**: what Lean has settled, what is suspected,
  effort against budget, failed attempts, plans that died. It is not a score and shows no chance.
- **The theory that fits is the AND/OR tree, not two players.** A goal is an OR over plans; a
  plan is an AND over lemmas. Nobody picks our worst lemma: it was true or false before we looked.
- **The opponent is built**: a refuter. Measured by the review on 36 planted false lemmas, the
  refuter of the first version caught 3. A numeric search found 26; Lean confirmed 15 cheaply.
- **A blunder ends a plan, not the goal.** A goal whose plans are all refuted "needs a plan".
  Its closed lemmas stay closed and are counted once, whoever reuses them.
- **Given up after the review:** `pn` and `dn` as readings, the chance interval, cL increments.
- **Not solved:** nothing measures difficulty, and no theorem says an estimate is right.

## 1. How to read this

- **Fetched**: a sub-agent opened that URL on 2026-12-20. **Not verified**: the source was
  blocked (arxiv.org, nature.com, lczero.org, chessprogramming.org), as marked.
- **Proved** names a theorem in `Core.lean`; **fails** names a compiled counterexample there.
- **Measured (review)** is read from `centilean-review.md`, part 2; I did not repeat it.

## 2. Research

### 2.1 What a Stockfish centipawn means today

| Claim | Source | Status |
|---|---|---|
| 100 cp "means the engine has a 50% probability to win from this position in selfplay at fishtest LTC time control" | github.com/official-stockfish/WDL_model, README | Fetched. The operator's belief is right |
| Win rate = 1 / (1 + exp(−(x − a)/b)); loss rate is the same at −x; draw is the rest. `a` is the internal value with a 50 % win rate; the printed score is `round(100 · v / a)` | Same README; `src/uci.cpp` on Stockfish master (`win_rate_model`, `to_cp`) | Fetched |
| `a` and `b` are cubic polynomials in the material on the board (clamped 17 to 78, divided by 58) | `src/uci.cpp` | Fetched |
| Introduced in Stockfish 15.1: "+1 is now no longer tied to the value of one pawn, but to the likelihood of winning the game" | Stockfish PR 4216 (merged 2022-11-05) and the 15.1 release notes, via api.github.com | Fetched |
| What went wrong before: since NNUE the score was "no longer related to" the old pawn value, and the score needed for a 50 % win rate drifted from 113 cp (June 2020) to 167 cp (July 2022) | PR 4216 | Fetched |
| Second repair: the anchor held only at move 32 until 16.1; PR 5121 anchors on material, fitted to "about 340M positions extracted from 5.6M fishtest LTC games" | WDL_model README; PR 5121 | Fetched. That Stockfish 17 was the first release with it: not verified |
| The games are Stockfish against itself at 60 s + 0.6 s; 0.00 means "nearly 100% chance of a draw" | Stockfish FAQ in the wiki | Fetched |
| Leela reports W − L and converts for display, by default `90 · tan(1.5637541897 · wl)`; older formulas remain in the code | `lc0/src/search/classic/search.cc` | Fetched. Its WDL head and current default: not verified |

Three lessons. (1) A unit named after material lost its meaning when the evaluator changed, and
was re-anchored to an **outcome frequency**. (2) The anchor **drifts** when the evaluator
changes, so it is refitted. (3) The number is a statement about **one player, one opponent and
one time control**. It is not a property of the position.

### 2.2 The search, and whether each idea carries over

Sources: the English Wikipedia page of each name (fetched), the Lc0 and Fairy-Stockfish wikis on
GitHub (fetched). How Fairy-Stockfish changes search per variant: not verified.

| Engine idea | What it is | Counterpart in proof search |
|---|---|---|
| Alpha-beta | Stop examining a move once it is shown worse than one already examined; same result as minimax | **Real, in a simpler form.** One proved plan decides an OR; one refuted lemma decides an AND; the rest need no work (`proved_stable`, `refuted_stable`). The α and β windows themselves have no meaning without a scalar value |
| Iterative deepening | Repeat a depth-limited search with growing limits | **Real.** Grow the budget per lemma instead of the depth: attempts add to a lemma's key until another lemma is tried (`fair`) |
| Quiescence | Do not evaluate an unstable position; search on until it is quiet | **Real.** Do not estimate a lemma while cheap automation can still change it: attack it first (section 5) |
| Horizon effect | Trouble beyond the depth limit is invisible | **Real, and worse.** A false lemma is invisible at any depth until attacked. This is trap 2 of `centicolons.md` 8.6 |
| Null move | Pass; if the position still wins, cut | **None.** There is no pass. The skeleton check ("the theorem compiles with only the lemmas missing") looks similar and is exact, not a heuristic |
| Late move reductions | Search later-ranked moves less deeply; re-search if one surprises | **Plausible, untested.** Smaller model and budget for lemmas ranked easy, as the runs did |
| Aspiration window | Search inside a guessed score window; a miss costs a re-search | **Weak.** A budget set from the estimate. Running out is a signal to replan, at the price of the work spent |
| Transposition table | A cache of positions already seen | **Real.** Results keyed by statement hash (the ledger's ids). It turns the tree into a graph, where proof numbers stop being bounds (R2) |
| Leela: PUCT search with a learned policy and value | Replaces rollouts by a network | **Real and dominant** in the systems of 2.3. It needs a value learned from very many outcomes, which we do not have |
| Fairy-Stockfish | Stockfish's search with rules and evaluation per variant | **Real as a warning.** One core, one calibration **per class** of problem, prover tier and budget. An anchor fitted on one class says nothing about another |

### 2.3 The closest existing theory

| Claim | Source | Status |
|---|---|---|
| An AND/OR tree reduces goals to conjunctions and disjunctions of subgoals; max nodes map to OR, min nodes to AND | Wikipedia, "And–or tree" | Fetched |
| Proof-number search (Allis): the proof number is the least number of leaves that must be proved to prove a node; proved: 0 and ∞; unknown leaf: 1 and 1; OR: pn = min, dn = sum; AND: pn = sum, dn = min; expand the most-proving node (lowest pn at OR, lowest dn at AND) | Wikipedia, "Proof-number search" | Fetched. The year 1994: from memory |
| Variants df-pn, PN², PDS-PN exist to save memory | Same page | Fetched. PN* and the authors: from memory |
| In a graph "the same node can be counted more than once, leading to incorrect proof and disproof numbers"; the graph-history-interaction problem | Müller, technical report TR01-09; Kishimoto and Müller, AAAI 2004 | **Not verified** (snippets). Proved here independently for the first part (R2) |
| HyperTree Proof Search: a hypergraph, tactics as edges; "we need to provide a proof of all subgoals created by a tactic"; a critic "estimates our ability to find a proof"; "the value of a parent is the product of values of its children (we assume that the solvability of subgoals is independent, for simplicity)" | huggingface.co/papers/2205.11491 and `facebookresearch/Evariste`, `mcts.py` | Fetched |
| Aristotle (Harmonic): Monte Carlo graph search; "This AND/OR structure makes finding a proof equivalent to a minimax problem"; "we augment each single-goal state with a state transition corresponding to the logical negation of that goal" | huggingface.co/papers/2510.01346 | Fetched |
| GPT-f and ReProver use best-first search ordered by cumulative log-probability; Draft-Sketch-Prove proves from a sketch with open conjectures | huggingface.co/papers/2009.03393, the ReProver README, huggingface.co/papers/2210.12283 | Fetched |
| AlphaProof couples a language model with AlphaZero-style reinforcement learning | Wikipedia, "Google DeepMind" | Fetched. Its backup rule and the Nature paper: not verified |
| Plausible is "a property testing framework for Lean 4"; `decide` reports when a proposition is false | Their sources on GitHub | Fetched. Plausible is already in `lean/lake-manifest.json` (read) |
| Brier score = mean of (forecast − outcome)², strictly proper, = reliability − resolution + uncertainty; rule of three: no event in n trials gives a 95 % interval of 0 to 3/n; rule of succession (s + 1)/(n + 2) | Wikipedia pages of those names | Fetched |

**Conclusion.** The operator's guess is right: *plan = OR choice, lemmas = AND* fits, and the
field already uses it. Minimax is the same arithmetic on three values, but no one optimises
against us, and a lemma or an idea shared by two plans fails in both at once. HTPS multiplies
child values to **rank** what to expand and says the independence is assumed; that is fine for
steering a search and not for a number shown to a reader (R1).

## 3. The review, finding by finding

| Finding | Judgement | Evidence, and what changed |
|---|---|---|
| F1. The state has no effort, attempts or blunders; `select` never learns and starves a plan | **Accepted** | Its examples compile here (`Ta`, `Tb`, `select_after_failure`, `starve`). New: `Run`, `view`, `pick`, `fair` |
| F1, the fix "let `select` read estimate + attempts" | **Refuted as stated** | Inside a plan `select` reads the refutation weights: with a proving weight of 100, lemma 1 is still named first (compiled). `pick` reads one key instead |
| F2. A refuted plan at the root can never be replanned; "refuted" reads as "false"; closed work counts a reused lemma twice | **Accepted** | Compiled (`repaired`: 10 for 5). New: `Goal`, `needsPlan`, work counted by lemma id |
| F2. "Live work falls to 0 overstates the loss" | **Accepted in wording, not in arithmetic** | Until a plan reuses them, no living plan needs those lemmas: live is 0. They are **idle**, not lost; after the repair live is 4 again (compiled) |
| F3. `dn` is 1 for every single plan, and 2 for two plans that fail together | **Accepted** | `dn_single_plan`. `dn` is no longer shown |
| F4. `pn` is not progress; the unsplit plan wins | **Accepted** | Compiled (`e0` against `e3`, `X`, `Y`, `lazy`). `pn` is no longer shown |
| F5. The chance is defined with a budget, the theorem has none; "+100 cL" is wrong; rule 3 can never be met; the interval is empty at 13 lemmas | **Accepted, all four** | Compiled. Section 8 |
| F6. Some theorems hold by construction | **Accepted** | Marked in section 7. `pruned_is_worse` holds for a constant key (compiled) |
| Part 2. The measurement | **Accepted as measured** | Section 5 is rebuilt on it |
| 3.4. "Any power above zero pays for itself" | **Not shown** | The cost counted is Lean time. The numeric search needed a generator written by hand per family (140 lines for 42 statements); that cost is not in the figure |
| 4. "Show plans alive: k" in place of `dn` | **Accepted with F3's own caveat** | k plans are not k chances when they rest on the same idea. The sentence in section 10 says so |

## 4. The state

Everything here is **measured**: read from the ledger, the journal or the register of lemma ids.

| Field | Unit | What is proved about it |
|---|---|---|
| **Status** of the goal | proved, working, needs a plan, statement refuted | Section 7, P13 to P15 |
| **Closed** | lemmas (and cc from the ledger core), **once per lemma id** | Never lowered (`history_mono`). Does not read the plans, so reuse cannot count twice |
| **Live** and **idle** | closed lemmas that a living plan uses, and those none uses | closed = live + idle; a new plan never lowers live |
| **Open** and **suspect** | lemmas of living plans | A suspect changes no status (`suspect_keeps_status`) |
| **Plans** alive, refuted | plans | Refuted plans stay listed; their count never falls |
| **Blunders so far** | refuted lemmas | Never falls |
| **Failed attempts** | per lemma, against the cap | Never falls; a failure is a step and changes the view |
| **Spent** against **budget** | the unit the run registered (tokens) | Never falls |
| **Attacks** | per lemma: kind and outcome (section 5) | Nothing; a list |

- **Two states that differ only in history are told apart** (compiled: `ra`, `rb`).
- The acceptance of a proof stays with `scripts/check_proofs.lua`. **Kept inside, not shown:**
  `pn`, as one possible estimate for `pick`. **Dropped:** `dn`, the chance interval, cL.

## 5. The adversary, rebuilt on the measurement

Measured (review) on 36 false variants of lemmas from the 889, 1084 and 269 plans, each with a
Lean proof of its negation, and 14 true controls. The totals are a compiled check (`measured`).

| Attack | Caught, of 36 | Note |
|---|---|---|
| Six tactics on the bare negation | **0** | The negation starts with ∃; none of them looks for a witness |
| `plausible` (100 or 2,000 instances) | **3** | 33 have no `Testable` instance; the result depends on the seed |
| Numeric search, exact arithmetic over small values | **26 candidates** | 8 cannot be computed |
| The six tactics on the candidate substituted in | **15 confirmed** | 11 remain: true counterexamples that need a proof of 1 to 13 lines |
| False alarms on the 14 controls | 0 | |

**Order of attack, for each new lemma, before a prover is paid:**

1. **Numeric search**, with its generator stored beside the lemma and the range it covered.
2. **Confirm** a candidate with the tactic list on the substituted instance.
3. **`plausible`**, for statements over ℕ without an inner ∃, with three fixed seeds.
4. A model-driven refuter, only for lemmas the search cannot compute. **Untested.**

The tactic list on the bare negation is dropped for lemmas. D3, row 4 uses it on statements;
that is the runtime design's to change.

**Five outcomes, never merged:**

| Outcome | Meaning | Effect |
|---|---|---|
| **Hit** | Lean checked the refutation | A blunder. Every plan using the lemma is refuted (`plan_refuted`) |
| **Suspect** | A counterexample was computed; Lean has not confirmed it | No status changes. The lemma gets no prover, and settling it comes before any other work (`advise_work`) |
| **Survived** | The search ran over a stated range and found nothing | Recorded with kind and range. Moves no number |
| **Not computable** | The attack cannot be run on this statement | Not survival |
| **Not attacked** | No generator was written | Not survival |

**Lemmas that stay unattacked** (measured): statements about objects that cannot be computed
(`iSup`, `tsum`, `Summable`, `Nat.nth`): 0 of 8, and most of the Erdős 269 plan is of this kind;
boundary mistakes whose only counterexample is irrational: 0 of 2; existence claims: 6 of 6
candidates not confirmed, so suspect at best. A wrong generator finds nothing and looks like
survival, so the range is recorded. Power is reported per kind of statement (0 of 8 to 4 of
4), from one sample written by the reviewer and biased to small counterexamples.

## 6. Selection, replanning and stopping

`advise` reads the state and returns one of seven answers (six have compiled examples):

| When | Advice |
|---|---|
| A plan has every lemma closed | hand to the checker |
| Lean checked a refutation of the statement itself | "statement suspect" (D6) |
| Spent ≥ budget (whether working or needing a plan) | stop: budget spent, attempt record (`advise_budgetSpent`) |
| Every plan is refuted, or none is written (and budget left) | write a plan (`advise_writePlan`) |
| A lemma of a living plan is suspect | settle it first |
| Otherwise | work on `pick`: the candidate with the least **estimate + failed attempts** |
| No candidate is left under its attempt cap | replan |

- **Fair (`fair`, `fair_bound`).** However the others fail, a candidate `j` is picked after at
  most (number of candidates) × (key of `j` + 1) failures elsewhere. So no lemma is repeated
  for ever while another waits, and no living plan starves. In `starve`, the second plan is
  tried after two failures (compiled). The bound is for an unchanged list of candidates;
  closing a lemma or reaching a cap only shortens the list (argued, not proved).
- **Fair is not good.** The theorem holds for every estimate, a useless one included. The
  estimate may be the plan's old `pn`, so a short plan goes first; `lazy` then gets the first
  attempts, and fairness is what moves on from it.

## 7. What is proved, and what is refuted

A theorem is about the model. "By construction": true because of how a definition is written (F6).

| | Statement | Theorem |
|---|---|---|
| P1 | The AND/OR backup is monotone, for whole trees too | `and_mono`, `or_mono`, `val_mono` |
| P2 | A refuted AND child refutes the plan; a proved OR child proves the goal | `all_refuted_left`, `any_proved_left` |
| P3 | In a tree a decided node stays decided when open lemmas are replaced | `proved_stable`, `refuted_stable` |
| P4 | In a tree `pn` and `dn` are the least cost to prove and to refute, and are attained | `pn_sound`, `pn_attained`, `dn_sound`, `dn_attained` |
| P5 | `pn = ∞` iff refuted; `dn = ∞` iff proved; `pn = 0` iff proved; both monotone in the weights | `pn_inf_iff`, `dn_inf_iff`, `pn_zero_iff`, `pn_mono` |
| P6 | Budget pruning is sound when estimates never overstate | `prune_sound` |
| P7 | Threshold pruning agrees with its own key (by construction) | `pruned_is_worse`, `prune_keeps_best` |
| P8 | Chance intervals from lemma intervals are sound for every dependence, for "a proof exists" | `interval_sound` |
| P9 | **With a budget only the upper bound survives** | `win_le_hi` |
| P10 | Surviving a sound attack never lowers a lemma's chance of being true | `survive_not_lower` |
| P11 | The Brier score is proper; one stated chance per class never beats the class's base rate | `brier_proper`, `never_beats_base_rate` |
| P12 | **A refuted lemma refutes exactly the plans that use it** | `plan_refuted`, `planVal_refuted_iff` |
| P13 | **The goal is refuted only by a refutation of its own statement** | `statementRefuted_iff` |
| P14 | **Every plan refuted: the goal needs a plan, and is not refuted** | `all_plans_refuted` |
| P15 | **A new living plan brings it back to working**; adding a plan keeps a proved goal proved; any step keeps a proved goal proved unless the statement itself is refuted | `replan_reopens`, `add_keeps_proved`, `goal_proved_stable` |
| P16 | **Closed = live + idle; adding an unproved plan never lowers live.** Closed work does not read the plans (by construction), so reuse counts once; replanning with fresh `todo` ids cannot inflate closed work or blunders | `closed_eq_live_add_idle`, `liveWork_add`, `replan_keeps_closed`, `replan_keeps_blunders` |
| P17 | **History only grows and run invariants (`reg.Nodup`, `p ≠ []`, registered) are preserved** | `history_mono`, `validRun_step` |
| P18 | **A suspect changes no status**; `view.suspects` equals `(suspectsOf s).length`; once proved, `openLive` and `suspects` are 0 | `suspect_keeps_status`, `view_suspects_eq_length`, `openLive_eq_zero_of_proved`, `suspects_eq_zero_of_proved` |
| P19 | **Fairness of `pick`** | `fair`, `fair_bound` |
| P20 | **A prover is paid only** for an open, unsuspected lemma of a living plan, under its cap, with budget left and no suspect waiting; exhausted budget stops both `working` and `needsPlan` | `advise_work`, `advise_work_view_suspects_zero`, `advise_budgetSpent`, `advise_writePlan` |
| P21 | **Multi-goal and nested DAG reachability (`swarm-live-work`):** only unproved nodes reachable from unproved roots via viable plans are live; suspects hold sibling work in both direct and nested plans | `live_implies_unknown`, `not_live_of_all_roots_decided`, `dispatchable_implies_live`, `dispatchable_no_suspect`, `suspect_holds_sibling`, `nested_suspect_holds_sibling`, `gh_state2_A_live`, `gh_state2_B_not_live`, `gh_state3_none_live` |

| | Rule that fails | Compiled counterexample |
|---|---|---|
| R1 | Multiplying lemma chances: 1/2 and 1/2 give 0 or 1/2, not 1/4 | `Ω4` |
| R2 | `pn`, `dn` and `closedN` with shared lemmas | `shared`, `sharedPlans`, `repaired` |
| R3 | Pruning on an overestimate; ranking by chance and pruning by effort | after `prune_sound`, `prune_keeps_best` |
| R4 | Scoring by absolute error; judging calibration from one run | section 8 of the model |
| R5 | The first version's state: same fields, different history | `Ta`, `Tb` |
| R6 | `select`: repeats one lemma, starves a plan, and "estimate + attempts" does not repair it | `select_after_failure`, `starve`, section 13 |
| R7 | `pn` as progress; `dn` as a reading | `e0`/`e3`, `X`/`Y`, `lazy`, `dn_single_plan` |
| R8 | The tree model after a blunder: no replan is possible | section 10 |
| R9 | The chance interval as "runs that end checked"; "+100 cL per survived attack" | section 10 |
| R10 | The interval at realistic size: 13 lemmas at 92 % give a lower bound of 0 | `chain` |

**Cannot be proved:** that an estimate is right; that `pick` chooses well; that an attack has
power (it is measured); that a surviving lemma is true; that the plans written are the plans
that exist. **Not proved, could be:** fairness while the candidate list or dynamic estimates change
(see `openspec/changes/swarm-live-work/` section 4).

## 8. The chance: dropped from the first version

- **Why.** The definition was "share of comparable runs that end kernel-checked within the
  budget"; the theorem was about "a proof exists in the tree" (R9). With a budget only an upper
  bound can be proved (P9), and at realistic size the lower bound was 0 anyway (R10).
- **Correction.** "A survived attack of power one half adds 100 cL" was true of the odds that
  the lemma is true and false of cL as defined (compiled: 3:7 becomes 3:5). No increment is stated.
- **What would bring it back, all four:**
  1. the chance is a **frequency of whole runs** in a class, never derived from lemma chances;
  2. at least 30 resolved runs in the class, with at least one lost and one out of budget;
  3. forecasts that **vary inside a class**, scored by Brier against the base rate of
     **earlier** runs (P11 shows the first version's rule could not be met);
  4. the anchor refitted whenever planner, tier or budget changes (the Stockfish lesson).
- cL keeps its definition on paper (100 cL = half of such runs end checked). It is not built.

## 9. Replay: four runs

From `lean/journal/erdos-{1084,889,269,835}/` (`steps.json`, `spans.jsonl`, `run.json`). Every
row is a compiled example (section 15 of the model).

**Assumed:** one plan per run entered Lean (ideas dropped on paper are not plans: 4 for 1084,
2 for 889); failed attempts = recorded compile attempts − 1; 1084 registered no token budget
and a cap of 12; the others 2,000,000 tokens and 20; the coordinator's tokens are not counted.

| Run, step (UTC) | Status | Closed | Open | Plans alive / refuted | Blunders | Failed | Tokens spent / budget |
|---|---|---|---|---|---|---|---|
| 1084, statement 08:42:37 | needs a plan | 0 | — | 0 / 0 | 0 | 0 | 0 / none |
| 1084, plan 08:44:28 | working | 0 | 5 | 1 / 0 | 0 | 0 | 55,806 / none |
| 1084, lemmas 3, 4 08:45:25 | working | 2 | 3 | 1 / 0 | 0 | 2 | 139,273 / none |
| 1084, lemmas 2, 5 08:45:26 | working | 4 | 1 | 1 / 0 | 0 | 2 | 221,777 / none |
| 1084, lemma 1 08:45:37 | all closed; kernel-checked 08:46:45 | 5 | 0 | — | 0 | 3 | 265,403 / none |
| 889, plan and proofs 09:51:02 | all closed; kernel-checked 09:52:15 | 5 | 0 | — | 0 | not recorded | 58,629 / 2,000,000 |
| 269, plan 09:53:28 | working | 0 | 13 | 1 / 0 | 0 | 0 | 82,460 / 2,000,000 |
| 269, lemmas 5, 9 09:55:42 | working (journal ends) | 2 | 11 | 1 / 0 | 0 | 0 | 169,658 / 2,000,000 |
| 835, plan 09:59:30 | working | 0 | 10 | 1 / 0 | 0 | 0 | 107,982 / 2,000,000 |
| 835, lemma 7 10:01:42 | working (journal ends) | 1 | 9 | 1 / 0 | 0 | 0 | 154,521 / 2,000,000 |

- **Attacks.** 1084: none recorded. 889: the journal says the planner "tested every lemma by
  computation before handing over", and the statement was tested below 40: a numeric attack
  survived, recorded in prose only, with no range. 269 and 835: none in the journals; the review
  attacked three open 269 lemmas and found nothing, on statements that are mostly not computable.
- **All four runs so far:** 4 plans written, none refuted; 13 lemmas closed of 33 planned, none
  refuted, none suspect; 3 failed compile attempts, all in 1084. With no blunder in 13 lemmas
  the 95 % bound on the blunder rate is 3/13, or 23 %. **Still nothing to show as a chance.**
- **Every run has one plan.** One false lemma would have sent each to "needs a plan". The
  compiled counterfactual for 1084 at 08:45:26: status needs a plan, closed 4, live 0, idle 4,
  blunders 1.
- 889 came from one agent in one span: no steps between "no plan" and "all closed".

## 10. The backwards trail on the website

This extends `website.md` section 5 and keeps W3, W10 and its section 8: fixed sentences,
units, no percent sign, no gauge, no trend line. **One "Recorded" block per event. There is no
"Estimated" line in the first version.**

What a reader is told, by field:

| State | Fixed sentence |
|---|---|
| working, one plan | "4 of 5 lemmas are checked. One plan exists. If one open lemma is false, a new plan is needed." |
| working, k plans | "k plans are open. They may rest on the same idea, so this is not k chances." |
| needs a plan | "Every plan so far was refuted. **The theorem itself has not been refuted.** A new plan is needed." |
| statement refuted | "Lean checked a counterexample to the statement as written." |
| idle lemmas | "n checked lemmas are not used by any current plan. They are still true." |
| suspect | "A possible counterexample to lemma i was computed. Lean has not confirmed it. Work on it is paused." |
| attacks | "Searched for counterexamples: found none in <range>" · "could not be searched" · "not searched" |
| effort | "169,658 of 2,000,000 tokens used · 0 failed attempts · 0 refuted lemmas so far" |

After a blunder (**invented for illustration; no such event exists**):

```
Lemma 3 was refuted                                    Plan 1 ended
Recorded   A counterexample was found and Lean checked it.
           Plans: 0 open, 1 refuted. Refuted lemmas so far: 1.
           2 checked lemmas are not used by any current plan.
           They are still true.
           The theorem itself has not been refuted. A new plan is needed.
           61,200 of 2,000,000 tokens used. 4 failed attempts.
What led to this:  Plan 1, lemma 3. Searched for counterexamples
           before proving: not searched.
```

A refuted plan closes a segment of the history. The drop a reader sees is in "used by a
current plan", never in "checked".

## 11. What does not carry over from chess

- **The unit**: a centipawn is fitted to millions of games between the same two players; we
  have four runs on four problems. **An opponent who chooses**: none, so no minimax value, no
  α and β, no null move. **Depth**: budgets and attempt caps replace it. **Independent
  moves**: plans share lemmas and ideas (R1, R2). **Self-play training**: no outcomes yet.
- Carried over: cut-offs, growing budgets, a cache by statement hash, refitting after a
  change, and testing a heuristic by outcome before believing it, as the review did.

## 12. A first small version

1. **Register**: lemma ids (statement hashes), plans as lists of ids, refuted plans kept.
2. **`scripts/centilean.lua`**: the `View` of section 4 from a journal snapshot; test vectors: section 9.
3. **Spans**: `lean.prove` gains failed attempts; new `lean.attack` (lemma, kind, range, outcome).
4. **Adversary**: steps 1 to 3 of section 5. The planner writes the generator with the lemma.
5. **`advise`** as a function of the snapshot, printed for the coordinator, never for readers.
6. The trail shows the "Recorded" block. No chance, no cL, no `pn`, no `dn`.

## 13. Questions only the operator can answer

1. **No chance at all in the first version**, with the four conditions of section 8 for its
   return: accepted? May runs be spent on problems expected to fail (condition 2)?
2. **Who writes the numeric generator**, and what may it cost per lemma? It is the one attack
   that worked, and its cost is the one figure nobody measured.
3. **A suspect pauses its lemma.** Who settles it, and within what budget?
4. **Unattackable lemmas** (most of the 269 plan): try the untested model refuter, or show "could not be searched"?
5. **Estimate for `pick`**: the plan's open-lemma count, the planner's label, or none? Fair for all three.
6. Is "If one open lemma is false, a new plan is needed" acceptable on a public page?
7. Should `lean/CentiLean/Core.lean` join a Lake library and the gate?
