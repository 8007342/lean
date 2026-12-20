# Design: CentiLEAN, a measure for the search for a proof

Status: proposal, 2026-12-20. Nothing is built. The model is `lean/CentiLean/Core.lean` (895
lines, core Lean only). It compiles with Lean 4.37.1 (`cd lean && lake env lean
CentiLean/Core.lean`): exit code 0, no warnings, no `sorry`, no `native_decide`, no new axiom;
the 29 theorems it prints use at most `propext`, `Classical.choice` and `Quot.sound`. This file
follows `centicolons.md` (sections 7 and 8) and `ledger-core.md`, and changes neither.

## 0. Summary

- **CentiLEAN is a state of five fields, not one number**: closed work, verdict, the least work
  left to prove and the least number of refutations that lose, a chance interval, and the
  evidence behind that interval. The first three are facts. The last two are estimates.
- **The right theory is the AND/OR tree with proof numbers, not minimax between two players.**
  A goal is an OR over plans; a plan is an AND over lemmas. Minimax is the special case where
  AND is a minimum (proved: `rank_and`, `rank_or`), but nobody chooses the worst lemma against
  us: a lemma was true or false before we looked.
- **The opponent is built, not met**: a refuter that attacks every open lemma. A Lean-checked
  refutation is a blunder, and it ends the plan (proved).
- **A scalar "cL" on the Stockfish pattern is defined but may not be shown yet.** Stockfish's
  +1.00 means a 50 % win rate because it was fitted to 5.6 million games. We have one run.
- **Refuted:** multiplying lemma chances; proof numbers as a bound when lemmas are shared;
  pruning by one number while ranking by another; "one run shows calibration".
- **Not solved:** nothing here measures difficulty, and no theorem says an estimate is right.

## 1. How to read this

- **Fetched** means a sub-agent opened that URL on 2026-12-20 and the claim is quoted or read
  from it. **Not verified** means the source was blocked (arxiv.org, nature.com, lczero.org,
  chessprogramming.org) and the claim rests on a search snippet or on memory, as marked.
- **Proved** names a theorem in `Core.lean`. **Fails** names a compiled counterexample there.
- **Measured** is read from a file or computed from the tree. **Estimated** is somebody's guess.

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
| Iterative deepening | Repeat a depth-limited search with growing limits | **Real.** Grow the budget per lemma instead of the depth (D6: 8 rounds, then replan). df-pn does this with proof-number thresholds (not verified) |
| Quiescence | Do not evaluate an unstable position; search on until it is quiet | **Real.** Do not estimate a lemma while cheap automation can still change it: run the cheap list of D6 on the lemma and on its negation first |
| Horizon effect | Trouble beyond the depth limit is invisible | **Real, and worse.** A false lemma is invisible at any depth until attacked. This is trap 2 of `centicolons.md` 8.6 |
| Null move | Pass; if the position still wins, cut | **None.** There is no pass. The skeleton check ("the theorem compiles with only the lemmas missing") looks similar and is exact, not a heuristic |
| Late move reductions | Search later-ranked moves less deeply; re-search if one surprises | **Plausible, untested.** Smaller model and budget for lemmas ranked easy, as the 1084 run did; a failure sends the lemma back at full budget |
| Aspiration window | Search inside a guessed score window; a miss costs a re-search | **Weak.** A budget set from the estimate. Running out is a signal to replan, at the price of the work spent |
| Transposition table | A cache of positions already seen | **Real.** Results keyed by statement hash (the ledger's ids). It turns the tree into a graph, where proof numbers stop being bounds (section 6, R2) |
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
field already uses it. Minimax is the same arithmetic on three values, but the picture of an
opponent who picks our worst lemma misleads in two ways. No one optimises against us, so a
value is a chance over our own ignorance, not a guaranteed score. And unlike a chess move, a
lemma shared by two plans fails in both at once. HTPS multiplies child values to **rank** what to
expand, and says the independence is assumed. That is fine for steering search. It is not
fine for a number shown to a reader (R1).

## 3. The state

| Field | Unit | Kind | What is proved about it |
|---|---|---|---|
| **Closed work** `C` | cc, from the ledger core | Measured | The ledger's T1 to T9. Here: no search step lowers it (`closed_mono`); new estimates cannot touch it (`reestimate_keeps_facts`) |
| **Live work** `L ≤ C` | closed lemmas in a plan that is not refuted | Measured | `live_le_closed`. Falls to 0 for a plan when one of its lemmas is refuted (example `almost`) |
| **Verdict** | proved, refuted, open | Computed from the tree | Monotone backup; stable once decided (section 6) |
| **To prove** `pn` | open lemmas, or estimated attempts when weights are given | Computed. With weight 1 it is a count; with other weights it is as good as the weights | Least over all ways to finish, and attained, **in a tree** (`pn_sound`, `pn_attained`) |
| **To lose** `dn` | refutations | Computed | Least number of false lemmas that kill the goal (`dn_sound`, `dn_attained`). `dn = 1` means one blunder loses |
| **Chance** `[lo, hi]` | share of comparable runs that end kernel-checked within the budget | **Estimated** | Only: if the lemma intervals are right, the goal's interval is right, whatever the dependence (`interval_sound`) |
| **Evidence** | `n` resolved forecasts of the same class; attacks survived, by kind | Measured | Nothing; it is a count |

The acceptance of a proof stays with `scripts/check_proofs.lua`. "Proved" in this model means
every leaf is closed; it does not replace the checker.

**The scalar, held back.** Following Stockfish: **100 cL means that half of the comparable
recorded runs in this state ended kernel-checked within their budget**, and
`cL = 100 + 100 · log2(p / (1 − p))`. So 0 cL is one chance in three and 200 cL is two in three.
The log-odds scale is chosen because independent evidence about **one** lemma adds on it: an
attack that would have caught half of the false lemmas adds 100 cL when it is survived. It
does not add across lemmas. A run has three outcomes, as a game has: kernel-checked (win),
refuted (loss), budget spent (draw). Proved and refuted are verdicts, not scores, as "mate" is
in chess. cL is not shown until section 7 allows it.

## 4. The adversary

For every open lemma, at the moment it is stated and before a prover is paid for it:

1. the cheap list of D6 on the **negation** (already required for statements by D3, row 4);
2. `plausible` and `decide` on small cases;
3. a prover given the negation, with a small fixed budget (what Aristotle does inside its search).

- **A hit counts only when Lean checks it**: a proof of the negation, or a counterexample that
  `decide` or the kernel confirms. An opinion that a lemma "looks false" is not a hit.
- **A hit is a blunder.** The lemma becomes `dead`, its plan is refuted (`all_refuted_left`),
  no later work rescues it (`refuted_stable`), live work falls and closed work stays.
- **Surviving a sound attack never lowers the chance that the lemma is true**
  (`survive_not_lower`). How much it raises it depends on the attack's **power**: the share of
  false lemmas it would have caught. An attack with no power changes nothing (compiled example:
  6 in 10 stays 6 in 10; with power 3 of 4 it becomes 6 in 7).
- **Power is measured, not assumed**: plant known-false lemmas (drop a hypothesis, turn ≤ into
  <, change a constant) and count how many each attack kind catches. Until that is done, a
  survived attack is shown as a count, and moves no number.
- At an AND node the selection rule works on the lemma that is cheapest to refute first. Bad
  news is cheapest early.

## 5. Selection, replanning and stopping

- **Next lemma** (`select`, the most-proving node): at a choice of plans, the plan with the
  least `pn`; inside a plan, the lemma with the least `dn`. While the verdict is open it always
  names an open lemma (`select_some`). With provers in parallel the rule decides where the
  strongest model and the largest budget go, not who waits.
- **Replan** when (a) a lemma is refuted: forced; (b) a lemma uses up its budget (D6: 8 repair
  rounds, 12 compile attempts in the 1084 run); (c) another plan's `pn` is lower by a set margin.
- **Stop** when the root is proved (hand to the checker), when every plan is refuted (file
  "statement suspect", D6), or when the problem budget of D6 is spent (an attempt record).
- **Pruning by budget** keeps a branch when its key is within the budget. Every pruned branch
  is ranked worse than every kept one (`pruned_is_worse`), and the best branch survives if any
  does (`prune_keeps_best`). If estimates never overstate the real cost, pruning at `pn > B`
  never drops a branch that could be finished within `B` (`prune_sound`). **We cannot promise
  that estimates never overstate**, and one overestimate prunes a cheap branch (compiled
  example). So a pruned plan is recorded as "set aside at budget B", not as dead.

## 6. What is proved, and what is refuted

All in `lean/CentiLean/Core.lean`. A theorem is about the model.

| | Statement | Theorem |
|---|---|---|
| P1 | The backup rules are monotone: better children never give a worse parent; for whole trees too | `and_mono`, `or_mono`, `val_mono` |
| P2 | A refuted AND child refutes the plan; a proved OR child proves the goal | `all_refuted_left/right`, `any_proved_left/right` |
| P3 | A decided goal stays decided under any later step (closing, refuting, splitting, replanning below it) | `proved_stable`, `refuted_stable` |
| P4 | `pn` is the least cost of any way to finish, and some way attains it; the same for `dn` and ways to lose | `pn_sound`, `pn_attained`, `dn_sound`, `dn_attained` |
| P5 | `pn = ∞` exactly when refuted; `dn = ∞` exactly when proved; with positive weights `pn = 0` exactly when proved | `pn_inf_iff`, `dn_inf_iff`, `pn_zero_iff` |
| P6 | Raising an estimate never lowers `pn` or `dn` | `pn_mono`, `dn_mono` |
| P7 | Budget pruning is sound when estimates never overstate | `prune_sound` |
| P8 | Threshold pruning never keeps a worse branch over a better one | `pruned_is_worse`, `prune_keeps_best` |
| P9 | Selection always finds an open lemma while the verdict is open | `select_some` |
| P10 | Chance intervals: AND gives `[lo₁ + lo₂ − 1, min(hi₁, hi₂)]`, OR gives `[max(lo₁, lo₂), min(1, hi₁ + hi₂)]`, sound for **every** joint distribution, and monotone | `interval_sound`, `lo_mono`, `hi_mono` |
| P11 | Surviving a sound attack never lowers a lemma's chance; a hit leaves none | `survive_not_lower`, `hit_refutes` |
| P12 | Closed work is never lowered by a search step or by new estimates; live ≤ closed | `closed_mono`, `reestimate_keeps_facts`, `live_le_closed` |
| P13 | The Brier score is proper: a stated chance other than the real frequency costs `n(a − k)²` more | `brier_proper` |

| | Rule that fails | Compiled counterexample |
|---|---|---|
| R1 | **Multiplying lemma chances.** Two lemmas at 1/2 each: the product says 1/4. If they exclude each other the plan's chance is 0; if they stand or fall together it is 1/2. Same lemma chances, so **no** rule reading only those can be right | `Ω4` |
| R2 | **Proof numbers with shared lemmas.** One lemma used twice: `pn = 2`, one proof suffices. Two plans sharing a lemma: `dn = 2`, one refutation kills both. Two such plans are not two chances | `shared`, `sharedPlans` |
| R3 | **Pruning when an estimate is too high**: an estimate of 9 for a lemma costing 1 is pruned at budget 5 | after `prune_sound` |
| R4 | **Ranking by chance, pruning by effort**: the branch ranked best is discarded | after `prune_keeps_best` |
| R5 | **Scoring by absolute error**: with 7 of 10 true, saying 100 % beats the honest 70 % | section 8 of the model |
| R6 | **Judging calibration from one run**: after one success, "100 %" scores better than "60 %" | same |
| R7 | **The honest interval is often empty of content**: ten lemmas at 90 % each give `[0, 90 %]`; the product would announce 35 % | `chain` |
| R8 | **"95 % done"**: four of five lemmas closed, the fifth refuted: closed 4, live 0 | `almost` |

**Cannot be proved, by anyone:**

1. **That an estimate is right.** `interval_sound`, `prune_sound` and `survive_not_lower` all
   take correct inputs as a hypothesis. Only outcomes can test it (section 7).
2. That a weight reflects difficulty. Trap 1 of `centicolons.md` 8.6 (one lemma can hold all
   the difficulty) stays open: at `pn = 1` the remaining lemma may be the whole problem.
3. That the adversary has power. Soundness of a hit is Lean's; power is an experiment.
4. That the tree is the right tree: a plan nobody wrote down has no node.

**Not proved here, but could be:** `pn` on graphs (it is not a bound, R2; an exact graph version
needs set costs); wider-than-binary nodes (nested binary nodes are used); that the interval of
P10 is the tightest possible at every node (both ends are reached in the two-lemma example only).

## 7. Calibration

- **Record before the outcome.** Each forecast is a line: problem, node, class, the stated
  chance or label, the budget, the time. Later one line resolves it: kernel-checked, refuted,
  or budget spent. A forecast edited after its outcome is void.
- **Class** = kind of node (lemma or plan) × the planner's label (easy, medium, hard) × prover
  tier × budget. Numbers from different classes are never pooled (the Fairy-Stockfish lesson).
- **Score**: Brier, with its three parts. Reliability says whether "7 in 10" came true 7 times
  in 10. Proper by P13; R5 shows why not a simpler score.
- **When a chance may be shown**, per class, all three: at least **30 resolved forecasts**; at
  least **one refuted outcome among them** (a class that has never seen a blunder cannot price
  one: with 0 blunders in n the 95 % bound on the blunder rate is still 3/n); and a Brier score
  better than always stating the class's base rate. Thirty is a proposal.
- **Before that, show counts**: "5 lemmas of this kind closed, 0 refuted, in 1 run".
  Never the rule-of-succession figure (6 in 7 here): it is mostly prior.
- **Refit** when the planner, a prover tier or a budget changes. Stockfish's anchor moved from
  113 to 167 cp in two years for that reason.

**Where we stand, honestly.** One finished run. It gives five lemma forecasts, made as labels
(three "easy", two "medium") and not as chances, all closed, none attacked, none refuted; and
one plan, which held. The theorem was easy and a proof existed and may have been in training
(journal README). By R6 this run cannot tell a calibrated planner from an overconfident one.
**No chance and no cL can be shown for any class today.**

## 8. Replay: Erdős 1084

From `lean/journal/erdos-1084/` (`steps.json`, `spans.jsonl`, `decisions.md`). The verdict,
`pn`, `dn` and the lemma counts are compiled examples (`e0` to `e4`, `row`).

**Assumed:** one plan entered the tree, because the four dropped ideas were "ruled out on paper"
and never written in Lean; every open lemma weighs 1 to prove and 1 to refute; the glue counts
as closed since the skeleton compiled; no lemma was cheap, so each holds 160 of the 800 cc of
`centicolons.md` 8.4 (the cheap list was not recorded as run); lemmas that finished in the same
second are one step.

| Step (UTC) | Verdict | Lemmas closed | cc | To prove `pn` | To lose `dn` | Attacks recorded | Chance | Tokens so far |
|---|---|---|---|---|---|---|---|---|
| Statement locked, 08:42:37 | open | no plan | 0 | 1 | 1 | 0 | not shown | not counted |
| Plan, 08:44:28 | open | 0 of 5 | 0 | 5 | 1 | 0 | not shown | 55,806 |
| Lemmas 3 and 4, 08:45:25 | open | 2 of 5 | 320 | 3 | 1 | 0 | not shown | 139,273 |
| Lemmas 2 and 5, 08:45:26 | open | 4 of 5 | 640 | 1 | 1 | 0 | not shown | 221,777 |
| Lemma 1, 08:45:37 | all leaves closed | 5 of 5 | 800 | 0 | ∞ | 0 | not needed | 265,403 |
| Check, 08:46:45; recheck, 08:47:43 | kernel-checked | 5 of 5 | 800 + `p.checked` | 0 | ∞ | — | — | 265,403 |

What the replay shows:

- **`dn` was 1 from the first second to the last open one.** One false lemma would have lost
  the run, and there was no second plan in Lean. At 08:45:26 the state was "4 of 5, 640 cc",
  which is exactly the shape of trap 2. The compiled counterfactual: lemma 1 refuted at that
  moment gives verdict refuted, live work 0, closed work unchanged.
- **No attack was recorded**, so nothing was known about the lemmas beyond the planner's labels.
  The run was safe in hindsight, not by evidence.
- **The honest interval at the plan step is 0 to 100 %** for lemma chances anywhere from 50 %
  to 100 % (compiled). It carries no information, and the table says "not shown".
- **In hindsight** the lemmas needed 8 compile attempts in all (2, 1, 3, 1, 1), so the weighted
  `pn` would have read 8, 4, 2, 0. That is a measurement after the fact, not a forecast: the
  planner's "medium" lemmas did take more attempts (2 and 3 against 1), in a sample of five.

## 9. The backwards trail on the website

This extends `website.md` section 5 and keeps its rules W3 and W10 and its section 8: fixed
sentences, units, no percent sign, no gauge, no trend line.

- **Two lines per event, never merged.** "Recorded" holds facts. "Estimated" holds the chance,
  set in a different style, always with its `n`, or the fixed sentence "No estimate: too few
  earlier runs of this kind (n = 1)".
- **A chance, once allowed, is printed as a frequency with its class**: "Plans like this ended
  checked in 21 of 30 earlier runs". cL appears in the detail view only, with its definition.
- **History is steps with breaks.** A blunder closes a segment. No line joins the segments.
- **Walking back from a blunder** leads to the event that stated the lemma, and shows what was
  known then: the label, the attacks it had survived, and the forecast.
- **The forecast that failed stays on the page**, marked "scored as a miss".

An event after a blunder would read (**invented for illustration; no such event exists**):

```
Lemma 3 was refuted                                   Plan 1 ended
Recorded   A counterexample was found and Lean checked it.
           Plan 1: 2 lemmas were closed. They are still true and still
           in the ledger. They no longer count towards this theorem.
           Live work 2 -> 0 lemmas. Closed work 2 lemmas, unchanged.
           Plans left: 0. A new plan is needed.
Estimated  Before this step: "plans like this ended checked in 21 of 30
           earlier runs". That estimate is now scored as a miss.
What led to this:  Plan 1 (lemma 3 was labelled "easy"; it had survived
           0 attacks)
```

And the same step of the real run, as it would read today:

```
Lemmas 2 and 5 were closed                            08:45:26
Recorded   4 of 5 lemmas closed. 1 open.
           One false lemma would end this plan. No other plan exists.
           Attacks on the open lemma: none recorded.
Estimated  No estimate: too few earlier runs of this kind (n = 0 then).
```

Fixed sentences, by field: `dn = 1` → "One false lemma would end this plan."; `dn = k > 1` and
no shared lemma → "It would take k false lemmas to end every plan."; shared lemmas → the count
is not shown (R2), and the shared lemma is named instead.

## 10. What does not carry over from chess

1. **The meaning of the unit.** A centipawn is fitted to millions of games between the same
   two players. A proof search has few runs, each on a different problem. cL may stay
   unpublishable for most classes for a long time. The state of section 3 does not need it.
2. **An opponent who chooses.** There is none; so no minimax value, no α and β, no null move.
3. **Depth.** A proof has no ply count that means the same thing in two branches. Budgets
   replace depth, and they are estimates.
4. **Independence of moves.** Plans share lemmas, and lemma chances are dependent. Sums and
   products over children are wrong in exactly the cases that matter (R1, R2).
5. **A static evaluation that can be trained by self-play.** Ours would have to be trained on
   outcomes we have not produced.

## 11. A first small version

No chance, no cL, no model download. Each item is one script or one record kind.

1. **Record the tree.** The journal's plan step already lists lemmas; add the plan's id and, for
   a replan, the parent goal. Dropped-on-paper ideas stay out of the tree.
2. **`scripts/centilean.lua`**: from a journal snapshot, compute verdict, closed, live, `pn` and
   `dn` with weight 1, and refuse to print `dn` when a lemma hash occurs twice. Its test vectors
   are the compiled examples of `Core.lean` (`e0` to `e4`, `almost`, `shared`).
3. **Adversary, step 1 and 2 of section 4**, as a span `lean.attack` (lemma number, kind,
   budget, hit or survived), under the telemetry rules of the runtime design, 15.5.
4. **Forecast lines** in the journal: the planner's label per lemma, written before the provers
   start, resolved by the checker. Brier is computed and stored, and shown nowhere.
5. **Planted false lemmas**: a small set per problem, to measure each attack kind's power.
6. The trail shows the "Recorded" line only. The "Estimated" line prints its fixed sentence.

## 12. Questions only the operator can answer

1. **Scalar.** Do you accept that CentiLEAN ships as a state of counts, with cL defined and
   held back until a class has 30 resolved forecasts including a blunder? Or should cL not
   exist at all until then?
2. **The anchor.** Is "100 cL = half of comparable runs end kernel-checked within budget" the
   right meaning, with budget-spent as a draw? And is the fixed log-odds slope acceptable?
3. **Blunders on purpose.** May runs be spent on planted false lemmas and on problems expected
   to fail? Without recorded losses no chance can ever be shown.
4. **Adversary budget.** What share of a problem's budget may the refuter spend before any
   prover starts?
5. **Classes.** Is the class key of section 7 right, and who labels difficulty: the planner
   alone, or a second agent that does not see the plan?
6. **Display.** Is "One false lemma would end this plan" acceptable on a public page for a
   proof that later succeeds?
7. **Home of the model.** Should `lean/CentiLean/Core.lean` join a Lake library and the gate,
   as asked for `Ledger/Core.lean` (`ledger-core.md`, question 7)?
