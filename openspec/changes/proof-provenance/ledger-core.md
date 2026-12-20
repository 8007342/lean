# Design: the ledger core

Status: proposal, 2026-12-20, second version (`refined` tightened, order independence proved).
The model is `lean/Ledger/Core.lean` (1224 lines, core Lean only). It compiles with Lean 4.37.1
(`cd lean && lake env lean Ledger/Core.lean`): exit code 0, no warnings, no `sorry`, no
`native_decide`, and the 23 theorems it prints use only `propext`, `Classical.choice` and
`Quot.sound`. Nothing is built in Rust yet. This file follows `centicolons.md`.

**A theorem here is about the model.** It says something about the Rust core only as far as
the two agree, which is what the test vectors in section 6 are for.

## 1. What the core is

One grading function for every project. A plug-in decides what counts as closed; the core adds
up and compares.

- An **item** has: `id` (declared, stable, the key), `hash` (of its content now), `seen` (the
  content hash the plug-in's evidence was run against), `weight`, `credit`, and `deps` (ids it
  depends on).
- **Fixed point.** `scale` = 1000. A credit of 1000 is 1.0. Weights are integers in milli-units
  by convention, so multipliers of 1.5, 1.25 and 0.5 stay exact. The core never divides.
- **Accepted credit:** `cred = min(credit, 1000)` if `seen = hash`, otherwise 0.
- **Effective credit:** `eff(item) = min(cred(item), eff(d) for each d in deps)`.
- **Output:** `earned` = sum of `weight × eff`, and `total` = sum of weights. The percentage is
  `earned / (total × 1000)`; the caller computes it.
- **Strict input.** Refused: a repeated id, a weight of 0, a dependency that is not an earlier
  line (this covers self-reference, forward references and cycles, so the dependencies are a
  DAG by construction), and `total × 1000 ≥ 2^64`. Empty input is `unmeasured`. A credit above
  1000 is clamped, not refused.
- **Order.** Lines list dependencies first. Any such order gives the same score
  (`order_independent`), so the core needs no sorting rule.

## 2. The decisions

### Q1. How partial credit passes through dependencies: the minimum

Any rule that obeys two laws (`Lawful`: the result is at most the item's own credit, and it does
not fall when credits rise) keeps "earned ≤ total" and "improving never lowers earned". That is
proved once, for all such rules (`earnedG_le`, `earnedG_mono`).

| Rule | Lawful? | Verdict |
|---|---|---|
| **Minimum** of own credit and each dependency's effective credit | Proved, `lawful_own` | **Chosen** |
| All or nothing: count only when every dependency is full | Proved, `lawful_ownGate` | Rejected: a cliff. A dependency at 0.999 wipes out a full item of weight 100000 |
| Product of credits along dependencies | Proved, `lawful_ownProd` | Rejected: a shared dependency is charged once per path (diamond: 0.25 where the minimum gives 0.5) |
| Leave blocked items out of the denominator | **Fails** | Improving one item from 0 to full lowers the grade from 1000/2000 to 2000/11000 |

The minimum is monotone, has no cliff (argued, not proved), and limits each dependent once.
For a plug-in that returns only 0 or full it equals all-or-nothing (checked on vectors only).

### Q2. A changed content hash under the same id: the credit resets to 0

Settled with the maintainer, and proved.

- `stale_no_credit`, `no_credit_survives`: if the evidence is not for the content the item has
  now, the accepted credit is 0 and the item earns nothing, whatever the plug-in reports.
- `fresh_credit`: once the evidence is re-run (`seen = hash`), the credit counts again.
- The step's label is `refined`. For the item, the transition is closed to open. So `refined`
  does not mean "earned did not fall".
- **Dependents** (`own_le_dep`, `blocked_by_dep`): every item that depends on the changed one,
  directly or through others, has effective credit 0 until the re-run. Their own credit is not
  touched: they are blocked, not reopened, and they earn again without their own evidence being
  re-run. If a dependent's evidence is only valid for the old content of what it depends on, the
  plug-in must put that content (or its interface) into the dependent's hash. The core cannot
  know this.
- The check is only as honest as `seen`: a plug-in that copies `hash` into `seen` defeats it.

### Q3. Integer division when a budget is split: `shares`

`shares w k` gives `k` parts: the first is `w / k`, the rest share what is left the same way.
`shares 10 3 = [3, 3, 4]`. Proved: the parts add up to exactly `w` (`shares_sum`), and none is 0
when `k ≤ w` (`shares_pos`). Rounding every share down gives 9 of 10; rounding up gives 12.

### Q4. A shared item with two parents: counted once

`earned` is a sum over items, not over paths. Diamond example: four items of 1000; with the
shared one open the score is 0 of 4000; closing it gives 4000000 of 4000.

### Q5. The regime, and what `refined` now requires

| Regime | Condition between the previous ledger and this one |
|---|---|
| `unmeasured` | No previous ledger, or either ledger is not strict input |
| `same` | The same ids, hashes, weights and dependencies in the same order |
| `refined` | All five conditions below |
| `replanned` | Anything else: in particular any dropped item |

1. The total is equal.
2. Every earlier item is still present, has lost no dependency, and has the same weight, or a
   smaller one if it was earning nothing (a **donor**). Its hash may have changed (Q2).
3. **Every new item arrives with no accepted credit.** It can close in a later ledger, where
   the change shows as credit.
4. **A fixed budget per parent, part 1:** no donor gave up more weight than the new items below
   it hold. "Below" means reached through dependencies that pass through new items only.
5. **Part 2:** every new item is below at least one donor.

Why this rule for 4 and 5. With several donors and shared new items, "which donor paid for
which piece" has no single answer, so the rule checks only what has one: nothing was created
(1), nobody gained weight (2), no donor's weight left its own subtree (4), and no new item sits
outside every donor's subtree (5). "Through new items only" makes a nested split in one step
work without the outer donor listing every descendant. It is one pass over the ledger.

Proved:

- `regime_total`: under `same` and `refined` the total is unchanged.
- `regime_keeps`: nothing is dropped, loses a dependency, gains weight, or loses weight while
  earning.
- `regime_new_open`: every new item has no accepted credit.
- **`regime_no_gain`: in a `same` or `refined` step in which no earlier item's accepted credit
  improved, earned does not rise.** So every rise in earned is a rise in the accepted credit of
  an item that already existed. The proof needs conditions 2 and 3 only (`no_gain`); 4 and 5
  are not used by any theorem. They decide where weight may go, not whether earned can rise.

Compiled examples, all `replanned`: the two regression cases (a donor hands 999 of 1000 to a new
item that arrives closed; the same with a new item the donor does not depend on, closed or
open); a donor whose weight lands below another donor; dropping a failing item; dropping one and
giving its weight to a new item; moving weight between two open items; removing the dependency
that blocked an item; taking weight from an earning item.

### Q6. The two-step version remains possible

Step 1: item 1 (open, 1000) keeps 1 and gives 999 to a new open item 2 it depends on. This is
`refined` and the score stays 0. Step 2: item 2 closes. This is `same`, and the score is 99.9 %.
If item 2 was trivial, nothing was achieved. **The core cannot prevent this, because it cannot
judge difficulty.** By `regime_no_gain` the gain is at least visible as a credit change on a
named item, in a named step.

What the reader can be shown (both are executable functions in the model):

- `donors`: for each `refined` step, who gave up weight and how much they kept. Here
  `(1, 1000, 1)`: the item kept 0.1 % of its weight. This is the tell.
- `largestOpen`: the weight of the heaviest item not at full effective credit. Here 999 after
  step 1 and 1 after step 2. Note that after the trick it is small: it shows where the remaining
  budget is, not where the remaining difficulty is.

**Recommendation: do not require equal `shares` in the core.** Equal shares would block this
exact 999-to-1 split, but not the trap: the same result comes from splitting off 999 trivial
pieces, each with an equal share. They would also stop a plug-in from giving cheap pieces almost
no weight, which is the one real defence (`centicolons.md` 8.4, rule 3), and they have no clear
meaning with shared pieces. Instead: the core conserves weight and reports `donors` with every
`refined` step and `largestOpen` with every score; the plug-in sets the weights by a published
rule (for Lean: weight 1 for a piece that cheap automation closes, `shares` for the rest); and
no grade is shown without the open count and the last split's `donors`.

## 3. What is proved

| | Statement | Theorem |
|---|---|---|
| T1 | Earned is at most the total | `earned_le` |
| T2 | Improving credit (same ids, weights, dependencies) never lowers earned | `earned_mono` |
| T3 | Splitting an item that earns nothing into itself plus open pieces with new ids, weights adding up, changes neither earned nor total | `split_invariant` |
| T4 | Adding an item that earns nothing never raises the percentage | `add_unearned_not_higher` |
| T5 | On strict input the score is full exactly when every item has full, current credit | `full_iff` |
| T6 | With no dependencies the score is the plain weighted sum; for 0-or-full credit it equals the earlier `score-checks` model (times 1000), tombstones aside | `flat_sum`, `flat_agrees` |
| T7 | A printed score is well formed, at most the total, and fits in 64 bits | `score_sound` |
| T8 | Two strict ledgers with the same items in different orders have the same earned and total | `order_independent` |
| T9 | No gain without a credit improvement on an existing item | `no_gain`, `regime_no_gain` |

## 4. What is not proved

1. **Conditions 4 and 5 of `refined`** are executable and tested by examples; no theorem states
   what they guarantee.
2. **`same` is order-sensitive.** A pure reordering is labelled `refined`. Its score is
   unchanged by T8.
3. **Even shares** (parts of `shares` differ by at most 1): by example only.
4. **Minimum equals all-or-nothing for 0-or-full credit**, and **no cliff**: not proved.
5. **`reason`**, which names why input was refused, is not tied to `wf` by a theorem.
6. **Parsing** of lines, and anything about the Rust code.
7. **Tombstones.** The core has none: a retired item is dropped, which is `replanned`.

## 5. What stays in the plug-in

| | Specs plug-in | Lean plug-in |
|---|---|---|
| Item | A requirement | A lemma of the proof skeleton; each statement-lane obligation of `centicolons.md` 8.3 |
| `hash` | Hash of the requirement text | Hash of the elaborated statement, plus the statements of the lemmas its proof uses if the proof is only valid for those |
| `seen` | The hash the litmus and trace evidence was recorded against | The statement hash at the commit `check_proofs.lua` checked |
| Weight | Base weight × multiplier, in milli-units | A share of the parent's budget; 1 for a piece that cheap automation closes |
| Credit | Evidence credit with caps and penalties, which may only lower it. The reported credits total 1.10 (`centicolons.md` F6); the core clamps at 1.0 | 0 or 1000: 1000 when the lemma's own proof has no `sorry` and only the standard axioms |
| `deps` | Requirements this one relies on, if declared | The lemmas the proof uses, so a parent earns only when everything below it is closed |

Also outside the core: whether a check can fail at all; whether pieces were split off to collect
weight; honesty of `seen`; and the acceptance of a proof, which stays with
`scripts/check_proofs.lua`.

## 6. Test vectors

Proposed line format, dependencies first: `<id> <hash> <seen> <weight> <credit> <deps>`, deps
separated by commas, `-` for none. All of these are compiled `example`s in section 12 of the
model. In the regime table, `id:weight:credit:deps` stands for a line with hash and seen 0.

| Input lines | Expected |
|---|---|
| (empty) | `unmeasured` |
| `1 0 0 1 1000 -` then `1 0 0 1 0 -` | `rejected duplicateId` |
| `1 0 0 0 1000 -` | `rejected zeroWeight` |
| `1 0 0 1 1000 2`; also `1 0 0 1 1000 1` | `rejected unknownDependency` |
| `2 0 0 1 1000 1` then `1 0 0 1 1000 -` | `rejected unknownDependency` |
| `1 0 0 18446744073709552 1000 -` | `rejected overflow` |
| `1 0 0 18446744073709551 1000 -` | `scored 18446744073709551000 18446744073709551` |
| `1 0 0 1500 1500 -`, `2 0 0 2000 400 1`, `3 0 0 500 1000 2` | `scored 2500000 4000` |
| `1 0 0 1000 0 -`, `2 0 0 1000 1000 1`, `3 0 0 1000 1000 1`, `4 0 0 1000 1000 2,3` | `scored 0 4000` |
| the same with item 1 at credit 1000 | `scored 4000000 4000` |
| `1 7 7 1000 1000 -`, `2 0 0 1000 1000 1` | `scored 2000000 2000` |
| `1 8 7 1000 1000 -`, `2 0 0 1000 1000 1` | `scored 0 2000` |
| `1 0 0 1000 1000 -`, `3 0 0 333 0 -`, `4 0 0 333 0 1`, `2 0 0 334 0 1,3,4` | `scored 1000000 2000` |
| `1 0 0 1000 0 -` | `scored 0 1000` |
| `2 0 0 999 1000 -`, `1 0 0 1 0 2` | `scored 999000 1000` |

| Previous | Current | Expected |
|---|---|---|
| none, or empty | `1:1:1000:-` | `unmeasured` |
| `1:1:0:-` | `1:1:1000:-` | `same` |
| `1 7 7 1000 1000 -`, `2:1000:1000:1` | `1 8 7 1000 1000 -`, `2:1000:1000:1` | `refined` |
| that current ledger | `1 8 8 1000 1000 -`, `2:1000:1000:1` | `same` |
| `1:1000:1000:-`, `2:1000:0:1` | `1:1000:1000:-`, `3:333:0:-`, `4:333:0:1`, `2:334:0:1,3,4` | `refined` |
| `1:1000:0:-` | `2:999:1000:-`, `1:1:0:2` | **`replanned`** (regression) |
| `1:1000:0:-` | `2:999:1000:-`, `1:1:0:-` | **`replanned`** (regression) |
| `1:1000:0:-` | `2:999:0:-`, `1:1:0:-` | `replanned` |
| `1:1000:0:-` | `2:999:0:-`, `1:1:0:2` | `refined` (step 1 of Q6) |
| `2:999:0:-`, `1:1:0:2` | `2:999:1000:-`, `1:1:0:2` | `same` (step 2 of Q6) |
| `1:1000:0:-`, `2:1000:0:-` | `3:1000:0:-`, `1:500:0:3`, `2:500:0:3` | `refined` |
| `1:1000:0:-`, `2:1000:0:-` | `3:1000:0:-`, `1:1:0:-`, `2:999:0:3` | `replanned` |
| `1:900:0:-` | `3:300:0:-`, `2:300:0:3`, `1:300:0:2` | `refined` |
| `1:1000:1000:-`, `2:1000:0:-` | `1:1000:1000:-` | `replanned` |
| the same | `1:1000:1000:-`, `3:1000:1000:-` | `replanned` |
| `1:900:0:-`, `2:100:0:-` | `1:100:0:-`, `2:900:0:-` | `replanned` |
| `1:1000:0:-`, `2:1000:1000:1` | `1:1000:0:-`, `2:1000:1000:-` | `replanned` |
| `1:1000:1000:-` | `1:500:1000:-`, `2:500:0:-` | `replanned` |
| `1:1000:1000:-`, `2:500:0:-` | `2:500:0:-`, `1:1000:1000:-` | `refined` |

For random testing, `Ledger.score` and `Ledger.regime` are executable: the method of
`centicolons.md` Appendix C applies unchanged once the Rust core exists.

## 7. Open questions

For the maintainer:

1. Is the line format of section 6 acceptable?
2. Will the core print `donors` with each `refined` step and `largestOpen` with each score?
3. Should a pure reordering be `same`? It needs an order-free comparison in the core.
4. Do the spec credits really total 1.10?

For the operator:

5. Do you accept that the two-step trap (Q6) is handled by showing it, not by forbidding it,
   and that equal shares are a plug-in rule and not a core rule?
6. `refined` covers a step in which a closed item reopened. Should the dashboard show such a
   step with its own word, for example "reopened"?
7. Should `lean/Ledger/Core.lean` join a Lake library and the gate? No build covers it today.
