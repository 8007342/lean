# Review: CentiLEAN, and a measurement of its adversary

Date: 2026-12-20. Reviewed: `centilean.md` and `lean/CentiLean/Core.lean`, neither edited.
The reviewer did not write them. No AI model was used in the experiment of part 2.

## 0. Verdict

- **The model compiles as claimed** (Lean 4.37.1, exit code 0, 29 theorems, standard axioms).
  The theorems about the AND/OR backup, `pn`, `dn` and the Fréchet intervals are correct.
- **The state is not enough to decide "continue, replan or stop".** It holds no effort spent,
  no attempt count and no history of blunders, and the rules of section 5 need all three.
- **Two of the five fields carry little or nothing.** `dn` is provably 1 for every single
  plan. The chance interval is empty of content for any plan of realistic size.
- **The adversary as written catches almost nothing.** The cheap tactic list on the negation
  caught 0 of 36 planted false lemmas. `plausible` caught 3. A numeric search written by hand
  for each statement found a counterexample for 26, and Lean confirmed 15 of those cheaply.
- **Recommendation:** keep closed work, the verdict and the evidence field; change live work
  and `pn`; drop `dn` and the chance interval from the first version; add spent effort and
  blunders so far; rebuild the adversary around numeric search.

## 1. How to read this

- **Compiled** means an `example` or `theorem` in `lean/.lake/tmp-review/Part1.lean`: a copy of
  `Core.lean` without its `#print` lines, followed by the review's additions.
- **Measured** means read from `attacks.out`, `num.out`, `confirm.out` or `seeds.out` there.
- To repeat, from `lean/`: `lake env lean .lake/tmp-review/<F>.lean` for `Part1`, `Verify`,
  `Attacks` (100 s), `Num`, `Confirm`, `Seeds`, one at a time. `lua analyse.lua` prints the tables.

## 2. Part 1: findings on the theory, most important first

### F1. The state lacks what the stopping rules read

Section 5 replans when "a lemma uses up its budget" and stops when "the problem budget is
spent". Neither budget, nor attempts, nor tokens is a field of the state or of `State` in the
model. The replay table of section 8 has a "Tokens so far" column that the state cannot fill.

- **Same fields, different situations (compiled, `Ta`, `Tb`).** One plan with two lemmas closed
  and one open; and the same plan after three earlier plans were refuted. Verdict, closed, live,
  `pn`, `dn` and both chance bounds are equal for every choice of estimates. An operator would
  stop the second sooner than the first, and cannot tell them apart.
- **A failed attempt changes nothing (compiled, `select_after_failure`, `starve`).** A failed
  attempt is the identity step, so `select` names the same lemma again, for ever. With one plan
  at one open lemma and a second plan at two, the second plan is never tried.
- **Smallest fix:** add two measured fields. (1) **Spent**: attempts, tokens and seconds for
  each open lemma and for the problem, each beside its budget. (2) **Blunders so far**: refuted
  lemmas and refuted plans. Then let `select` read `estimate + attempts` in place of the
  estimate, so that a lemma which keeps failing loses its place.

### F2. The model cannot replan after a blunder

- `refuted_stable` says a refuted root stays refuted under every step. So after lemma 1 of the
  1084 plan is refuted, no step of the model adds a new plan (compiled). Section 5 says a
  replan is then "forced". The model cannot express its own rule.
- So "refuted" at the root means "no plan is left in the tree". A reader will take it to mean
  "the theorem is false". The verdict needs another name.
- To allow a replan, every goal needs a standing open alternative, "a plan not yet written"
  (compiled, `withReserve`). Then the root is never refuted and `pn` is at most that
  alternative's weight: before and after the blunder the state reads "open, `pn` 1".
- **Closed work counts a lemma once per plan that uses it (compiled, `repaired`).** After the
  blunder, a repaired plan that reuses the four closed lemmas and the glue gives closed 10, with
  5 distinct pieces. The document forbids `dn` on shared lemmas (R2) and misses that closed and
  live work have the same fault.
- **"Live work falls to 0" overstates the loss.** All 36 false variants of part 2 are one edit
  away from a true lemma. A real blunder of that kind is repaired by restating one lemma, and
  the other closed lemmas stay useful. The document's sentence "They no longer count towards
  this theorem" would be wrong for every one of them.

### F3. `dn` says nothing for one plan, and too much for two

- **Compiled, `dn_single_plan`:** for every tree without a choice of plans whose verdict is
  open, `dn = 1` with unit weights. The replay's remark that "`dn` was 1 from the first second
  to the last" is a theorem about all single plans, not an observation about that run.
- **Compiled:** two plans with different lemma ids give `dn = 2`. If the second lemma is the
  first one restated, both fail together and the second plan adds no chance (the model's own
  `Ω4`). The hash check of section 11 sees no shared lemma and prints "It would take 2 false
  lemmas to end every plan".

### F4. `pn` is not progress

- **Compiled:** "statement locked, nothing done" (`e0`) and "4 of 5 lemmas closed" (`e3`) have
  the same verdict, `pn` and `dn`. Writing the plan raised `pn` from 1 to 5.
- **Compiled, `lazy`:** a plan that is one lemma, "the theorem again", has `pn = 1`. It beats a
  plan with three of five lemmas closed, and `select` works on it. Unit weights reward not
  splitting; this is trap 1 of `centicolons.md` 8.6 in reverse.
- **Compiled, `see0` to `see2`:** a split raises its plan's `pn`, so the selection moves to the
  other plan, and back after the next split.
- **Compiled, `X`, `Y`:** a worse state looks better. One open lemma with real cost 50 reads
  `pn = 1`, closed 4. Three open lemmas of real cost 1 read `pn = 3`, closed 0. The document
  admits this for weights; the display still calls the number "to prove".

### F5. The chance field and the calibration rules

- **The definition and the theorem differ.** The document defines chance as the "share of
  comparable runs that end kernel-checked within the budget". `interval_sound` is about
  `holds`, which has no budget and no search order. Compiled: a world where the goal "holds",
  while `select` works for ever on a lemma that is unprovable there. The theorem bounds the
  chance that a proof exists in the tree, not the chance that the run finds it.
- **The 100 cL step is wrong for cL as defined (compiled).** Ten runs: 3 checked, 3 with a true
  lemma and the budget spent, 4 with a false lemma. An attack that catches half of the false
  ones doubles the odds that the lemma is true (6:4 to 6:2). The odds of a checked run, which
  is what cL measures, go from 3:7 to 3:5: about 49 cL, not 100.
- **Rule 3 of section 7 cannot be met by labels (compiled, `never_beats_base_rate`).** The
  class key contains the planner's label, so a label is one stated chance per class. By the
  model's own `brier_proper`, no single chance scores better than the class's base rate.
  The rule needs forecasts that vary inside a class, or a base rate taken from earlier runs.
- **The interval is empty for real plans (compiled).** A plan of `n` lemmas has lower bound 0
  unless every lemma is above `1 − 1/n`. For the 13 lemmas of the Erdős 269 plan that is above
  92 %. The document's R7 says as much; the field should then not be in the first version.

### F6. Theorems that hold by construction

True, and they prove less than section 6 of the document suggests.

| Theorem | Why it says little |
|---|---|
| `reestimate_keeps_facts` | The proof is `⟨rfl, rfl⟩`: closed and verdict are defined without the estimates |
| `pruned_is_worse`, `prune_keeps_best` | True for any key, including a constant one (compiled). "Worse" means "larger key" |
| `select_some` | Also true of "leftmost open lemma", which reads no estimate (compiled, `leftmost_some`), and which is what `select` does at every step of the replay. Nothing proves that `select` is a good choice |
| `hit_refutes` | Restates its hypothesis `sound` |
| `closed_mono`, `proved_stable`, `refuted_stable` | True because a step can only replace an open lemma. Abandoning or replacing a plan is not a step |

Sound and stated as the document says: P1, P2, P4 to P6 (for trees), P7, the first half of
P11, P13. The model's `State` has no evidence field.

## 3. Part 2: the adversary, measured

### 3.1 Method

- **Statements:** 53, written from the lemma files of the three proof directories.
  **36 false variants**, each with a Lean proof of its negation (standard axioms only).
  **14 true controls**, each with a Lean proof; four of them are near-miss variants that stay
  true (for example the bound `4 ≤ m` where the plan has `5 ≤ m`). **3 open**: see 3.5.
- **Mistakes planted:** dropped hypothesis 16; wrong bound, constant or index 9; sign, reversed
  inequality or dropped term 6; `≤` for `<` 3; wrong quantifier or missing tie case 2.
- **Attacks**, each under Lean's default limit of 200,000 heartbeats, all in one process:
  1. Six tactics on `¬ S`, each tried bare and after `push_neg`: `decide`, `simp`, `omega`,
     `norm_num`, `grind`, `aesop`. A hit is a proof with no error and no `sorry` (checked: `S00`).
  2. `plausible` on `S`, with 100 and with 2,000 instances; and on a copy of `S` over ℚ for
     the 11 real-number variants where that is a one-word change.
  3. A numeric search: exact arithmetic over small values, written by hand for each family of
     statements (`Num.lean`, 11 search functions, 140 lines for 42 statements).
  4. Confirmation: the candidate from step 3 is substituted into `S`, and the six tactics are
     run on the negation of that instance.

### 3.2 Results by attack kind

| Attack | False caught, of 36 | Could not handle, and why | False alarms, of 14 | Mean ms per statement | Longest ms |
|---|---|---|---|---|---|
| `decide` on the negation | 0 | 34: no `Decidable` instance for an unbounded `∀` | 0 | 17 | 31 |
| `simp` | 0 | 0: it runs and stops at `∃ x, …` | 0 | 172 | 503 |
| `omega` | 0 | 36: the goal is not linear arithmetic | 0 | 13 | 27 |
| `norm_num` | 0 | 0: as `simp` | 0 | 239 | 585 |
| `grind` | 0 | 0: it fails | 0 | 45 | 143 |
| `aesop` | 0 | 0: it leaves the `∃` goal | 0 | 1,279 | 7,794 |
| `plausible`, 100 instances | 3 | 33: no `Testable` instance (ℝ, `Set ℕ`, `Finset (ℝ^2)`, an inner `∃`) | 0 | 15 | 113 |
| `plausible`, 2,000 instances | 3, the same | 33 | 0 | 15 | 111 |
| `plausible` over ℚ | 0 of 11 | 11: no `Testable` instance | 0 | 12 | 18 |
| Numeric search | 26 candidates | 8: not computable (`iSup`, `tsum`, `Summable`, `Nat.nth`) | 0 | 9 | 73 |
| Confirmation of the 26 | 15 Lean-checked | 11 need a short proof | — | 238 | 729 |

- All tactic and `plausible` attacks on all 53 statements took 95 seconds of Lean time, about
  1.8 seconds per statement; `aesop` used 71 % of it.
- **`plausible` depends on the seed (measured, 20 seeds):** it found the counterexample of
  F01 with 10 seeds, of F02 with 14 and of F04 with 20.
- Confirmation by tactic: `norm_num` 15, `simp` 9, `grind` 9, `aesop` 9, `decide` 4, `omega` 2.
- No attack of any kind reported a hit on a true statement. For a Lean-checked hit that cannot
  happen. The numeric search found no candidate in the 13 controls it could compute.

### 3.3 Results by source lemma

| Source lemma | False variants | Tactics on negation | `plausible` | Numeric candidate | Lean-checked cheaply |
|---|---|---|---|---|---|
| 889 `NeThreePow` | 2 | 0 | 2 | 2 | 2 |
| 889 `OtherPrime` | 2 | 0 | 1 | 2 | 1 |
| 889 `EvenExponent`, `Split` | 5 | 0 | 0 | 5 | 0 |
| 889 `Bridge` | 2 | 0 | 0 | 0 | 0 |
| 1084 `SectorInner` | 7 | 0 | 0 | 5 | 5 |
| 1084 `ExistsTop` | 3 | 0 | 0 | 3 | 3 |
| 1084 `DistOfInner`, `CountByOrientation` | 3 | 0 | 0 | 3 | 0 |
| 269 `SumInvSq` | 4 | 0 | 0 | 4 | 4 |
| 269 `SmoothCount` | 2 | 0 | 0 | 2 | 0 |
| 269 `LacunarySummable`, `SmallProduct`, `IrrationalCriterion`, `Enum`, `PartialLcm`, `FactorizationLcm` | 6 | 0 | 0 | 0 | 0 |
| **Total** | **36** | **0** | **3** | **26** | **15** |

By kind of mistake, numeric candidates found: dropped hypothesis 10 of 16; bound, constant or
index 8 of 9; sign, reversed or dropped term 5 of 6; `≤` for `<` 1 of 3; quantifier or tie 2 of 2.

### 3.4 How strong the cheap adversary is

- **As the document specifies it** (section 4, steps 1 and 2: the cheap list on the negation,
  `plausible`, `decide`): **3 of 36, or 8 %**. The tactic list alone: 0 of 36, so its power is
  below 8 % with 95 % confidence. By the document's own example, surviving it moves no number.
- **Why:** a planner's lemma starts with `∀`. Its negation starts with `∃`, and none of the
  six tactics searches for a witness. With the witness supplied they do well: 15 of 26.
- **With a numeric search added:** 15 of 36 (42 %) become Lean-checked hits with no proof
  written. Another 11 (31 %) have a computed counterexample that needs a proof of 1 to 13
  lines (`Verify.lean`). 10 (28 %) are missed entirely.
- **What it misses:**
  1. **Statements about objects that cannot be computed: 0 of 8.** A supremum over all `k`
     (`v₀`), a `tsum`, `Summable`, `Nat.nth` over an arbitrary set of primes. Most lemmas of
     the Erdős 269 plan are of this kind, and so is the dropped `n + k ≠ 0` of `Bridge`.
  2. **Boundary mistakes whose only counterexample is irrational: 0 of 2.** `≤` for `<` at the
     60° sector edge fails only at `(−1/2, √3/2)`. No rational grid reaches it.
  3. **Existence claims, even when the candidate is right: 6 of 6 not confirmed.** "9 has no
     prime factor other than 3" needs a proof, not a tactic.
- **The numeric search is not a fixed list.** Each family needed its own generator (rational
  points on the unit circle, subsets of a small grid, `Nat.primeFactorsList`). Somebody has to
  write it for each new lemma, and a wrong generator finds nothing and looks like survival.
- **Limits.** One sample of 36, written by the reviewer, and kept only when falsity could be
  settled quickly. That favours small counterexamples, so real power on a planner's own
  mistakes is probably lower than 42 %. Step 3 of section 4 needs a model and was not tested.
- **Cost.** Under 2 seconds of Lean per lemma for every attack together, against about 41,000
  tokens for one prover on one lemma in the 1084 run. Any power above zero pays for itself.

### 3.5 A by-product: ten lemmas of the 269 plan are still `sorry`

Ten of the 13 files in `Erdos269Infinite/` end in `sorry`, so their statements are open, not
true. The review proved `sum_inv_sq_le` itself (15 lines, in `Verify.lean`) to keep it as a
control, and moved `LacunarySummable`, `SmallProduct` and `SmoothCount` to an "open" group.
No attack found anything against those three, which by 3.4 is weak evidence.

## 4. Recommendations

| Item | Verdict | What to do |
|---|---|---|
| Closed work `C` | **Keep** | Count distinct lemma hashes, not tree leaves (F2) |
| Live work `L` | **Change** | Same counting. After a blunder say "at risk until the lemma is restated", not 0 (F2) |
| Verdict | **Keep, rename** | "Refuted" at the root becomes "no plan left". Model the unwritten plan (F2) |
| To prove `pn` | **Change** | Show it as "open lemmas in the shortest plan", never as progress or work left. No weights before calibration (F4) |
| To lose `dn` | **Drop as a number** | Show "plans alive: k" and name the lemmas every plan needs (F3) |
| Chance `[lo, hi]` and cL | **Drop from the first version** | Keep the definitions on paper. Fix the definition against `holds`, the 100 cL step and rule 3 before any use (F5) |
| Evidence | **Keep, extend** | Attacks survived by kind, each with its measured power from section 3; forecasts resolved |
| Spent, blunders so far | **Add** | The smallest fix of F1. Without them no rule of section 5 can be evaluated |
| `select` | **Change** | Feed it attempts; otherwise it starves a plan (F1) and seesaws (F4) |
| Adversary | **Change** | See below |

The adversary, in order of use:

1. **Drop the tactic list on the bare negation.** It caught 0 of 36.
2. **Add a numeric search as the first attack**, with its generator stored beside the lemma,
   and record "not computable" as its own outcome. It is not survival.
3. **Run the tactic list on the substituted instance** to turn a candidate into a hit.
4. **Add a third result, "suspect"**: a computed counterexample that Lean has not confirmed.
   The document counts only Lean-checked hits; that rule would throw away 11 of the 26
   candidates here. A suspect lemma should hold back its prover until someone settles it.
5. **Keep `plausible`** for statements over ℕ without an inner `∃`, with a fixed seed and at
   least three seeds; it is cheap and caught 3.
6. **Spend the model-driven refuter (step 3 of section 4) on the lemmas the search cannot
   compute.** There the cheap adversary has no power at all. That step is untested.
7. **Report power per kind of statement, never one number.** Here it ran from 0 of 8 to 4 of 4.
