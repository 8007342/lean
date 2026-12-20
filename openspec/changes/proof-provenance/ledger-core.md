# Design: the ledger core

Status: proposal, 2026-12-20, third version (string ids, a parser, an order-free regime). The
model is `lean/Ledger/Core.lean` (1537 lines, core Lean only). It compiles with Lean 4.37.1
(`cd lean && lake env lean Ledger/Core.lean`): exit code 0, no warnings, no `sorry`, no
`native_decide`, and the 25 theorems it prints use only `propext`, `Classical.choice` and
`Quot.sound`. Nothing is built in Rust yet. This file follows `centicolons.md`.

**A theorem here is about the model.** It says something about the Rust core only as far as
the two agree, which is what the vectors in section 6 are for.

## 1. What the core is

One grading function for every project. A plug-in decides what counts as closed; the core adds
up and compares.

- An **item** has: `id` (declared, stable, the key), `hash` (of its content now), `seen` (the
  content hash the plug-in's evidence was run against), `weight`, `credit`, and `deps` (ids it
  depends on). Ids and hashes are opaque tokens: the model is generic in their type and the
  proofs use only equality. The parser makes them strings.
- **Fixed point.** `scale` = 1000. A credit of 1000 is 1.0. Weights are integers in milli-units
  by convention, so multipliers of 1.5, 1.25 and 0.5 stay exact. The core never divides.
- **Accepted credit:** `cred = min(credit, 1000)` if `seen = hash`, otherwise 0.
- **Effective credit:** `eff(item) = min(cred(item), eff(d) for each d in deps)`.
- **Output:** `earned` = sum of `weight × eff`, and `total` = sum of weights. The percentage is
  `earned / (total × 1000)`; the caller computes it.
- **Strict input.** Refused: a repeated id, a weight of 0, a dependency that is not an earlier
  line (this covers self-reference, forward references and cycles, so the dependencies are a
  DAG by construction), and `total × 1000 ≥ 2^64`. Empty input is `unmeasured`.
- **Order.** Lines list dependencies first. Any such order gives the same score
  (`order_independent`) and the same regime (`regime_reorder`), so the core needs no sorting.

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

The minimum is monotone, has no cliff (argued, not proved), limits each dependent once, and for
a 0-or-full plug-in equals all-or-nothing (checked on vectors only).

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

`earned` is a sum over items, not over paths. Diamond: four items of 1000; with the shared one
open the score is 0 of 4000; closing it gives 4000000 of 4000.

### Q5. The regime, and what `refined` now requires

| Regime | Condition between the previous ledger and this one |
|---|---|
| `unmeasured` | No previous ledger, or either ledger is not strict input |
| `same` | Each ledger has, for every item of the other, an item with the same id, hash, weight and dependencies. The order does not matter; credit and evidence may differ |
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

Proved: under `same` and `refined` the total is unchanged (`regime_total`); nothing is dropped,
loses a dependency, gains weight, or loses weight while earning (`regime_keeps`); every new item
has no accepted credit (`regime_new_open`); and **in a `same` or `refined` step in which no
earlier item's accepted credit improved, earned does not rise (`regime_no_gain`).** So every
rise in earned is a rise in the accepted credit of an item that already existed. The proof
needs conditions 2 and 3 only; 4 and 5 decide where weight may go, and no theorem uses them.
Section 6 lists the `replanned` cases, including the two regressions.

### Q6. The two-step version remains possible

Step 1: `hard` (open, 1000) keeps 1 and gives 999 to a new open item `easy` it depends on:
`refined`, score still 0. Step 2: `easy` closes: `same`, score 99.9 %. If `easy` was trivial,
nothing was achieved. **The core cannot prevent this, because it cannot judge difficulty.** By
`regime_no_gain` the gain is at least a credit change on a named item, in a named step.

What the reader is shown, beside every grade:

- `donors`: who gave up weight since the previous ledger and how much they kept. Here
  `hard 1000→1`: the item kept 0.1 % of its weight. This is the tell.
- `largestOpen`: the weight of the heaviest item not at full effective credit: 999 after step 1
  and 1 after step 2. After the trick it is small: it shows where the remaining budget is, not
  where the remaining difficulty is.

**Recommendation: do not require equal `shares` in the core.** Equal shares would block this
999-to-1 split, but not the trap: the same result comes from splitting off 999 trivial pieces.
They would also stop a plug-in from giving cheap pieces almost no weight, which is the one real
defence (`centicolons.md` 8.4, rule 3), and they have no clear meaning with shared pieces. The
core conserves weight and reports; the plug-in sets weights by a published rule.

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
| T10 | The regime does not depend on order: a pure reordering of the same items is `same` | `regime_same_of_keys`, `regime_reorder` |

## 4. What is not proved

1. **Conditions 4 and 5 of `refined`** are executable and tested by examples; no theorem states
   what they guarantee.
2. **The parser** is executable and tested by 32 vectors; no theorem is stated about it.
3. **Even shares** (parts of `shares` differ by at most 1): by example only.
4. **Minimum equals all-or-nothing for 0-or-full credit**, and **no cliff**: not proved.
5. **`reason`**, which names why input was refused, is not tied to `wf` by a theorem.
6. **The vectors of section 6** are checked by evaluation (`#guard`), not by the kernel. The
   same cases with numeric ids are also kernel-checked `example`s (section 13 of the model).
7. **Tombstones.** The core has none: a retired item is dropped, which is `replanned`.
8. Anything about the Rust code.

## 5. What stays in the plug-in

| | Specs plug-in | Lean plug-in |
|---|---|---|
| Item | A requirement | A lemma of the proof skeleton; each statement-lane obligation of `centicolons.md` 8.3 |
| `hash` | Hash of the requirement text | Hash of the elaborated statement, plus the statements of the lemmas its proof uses if the proof is only valid for those |
| `seen` | The hash the litmus and trace evidence was recorded against | The statement hash at the commit `check_proofs.lua` checked |
| Weight | Base weight × multiplier, in milli-units | A share of the parent's budget; 1 for a piece that cheap automation closes |
| Credit | Evidence credit with caps and penalties, which may only lower it. The reported credits total 1.10 (`centicolons.md` F6); the plug-in must cap its sum at 1000, because the parser refuses more | 0 or 1000: 1000 when the lemma's own proof has no `sorry` and only the standard axioms |
| `deps` | Requirements this one relies on, if declared | The lemmas the proof uses, so a parent earns only when everything below it is closed |

Also outside the core: whether a check can fail at all; whether pieces were split off to collect
weight; honesty of `seen`; and acceptance of a proof (`scripts/check_proofs.lua`).

## 6. The line format and the test vectors

One item per line: `<id> <hash> <seen> <weight> <credit> <deps>`. The model's `parse` and `grade`
are executable, so the Rust parser can be tested against them too.

| Field | Rule | Refusal |
|---|---|---|
| Line | Ends with `\n`. Empty lines are skipped. No comments. Six fields, separated by exactly one space | `fieldCount` |
| `id` | 1 to 96 characters from `A-Z a-z 0-9 _ . : -`. The id `-` alone is refused, because `-` means "no dependencies" | `badId` |
| `hash`, `seen` | Exactly 16 characters from `0-9 a-f`. Upper case is refused, so one hash has one spelling | `badHash` |
| `weight`, `credit` | 1 to 20 decimal digits, below 2^64, no sign. Leading zeros are accepted | `badNumber` |
| `credit` | **Above 1000 is refused.** The core function still clamps for callers that build items directly, but a plug-in that prints 1100 has a bug worth hearing about | `creditRange` |
| `deps` | `-`, or ids separated by single commas | `badId` |

A refusal carries the 1-based line number, counting empty lines. The first failing check names
it, in the order: field count, id, hashes, numbers, credit range, dependencies. A previous
ledger that does not parse counts as no previous ledger.

**Output** for every grade: the score, the regime, `largestOpen` (weight of the heaviest item
not at full effective credit; 0 if there is no score) and `donors` (items that gave up weight
since the previous ledger, as `id before→after`, in the previous ledger's order; a dropped item
shows as kept 0; empty when the regime is `unmeasured`).

All vectors below are `#guard` lines in section 14 of the model. `Z` is `0000000000000000`, and
`id:weight:credit:deps` stands for the line `id Z Z weight credit deps`.

| Previous | Current | Score | Regime | Open | Donors |
|---|---|---|---|---|---|
| none | (empty), or only empty lines | `unmeasured` | `unmeasured` | 0 | |
| none | `a:1:1000:-`, `a:1:0:-` | `rejected duplicateId` | `unmeasured` | 0 | |
| none | `a:0:1000:-` | `rejected zeroWeight` | `unmeasured` | 0 | |
| none | `a:1:1000:b`; also `a:1:1000:a`; also `b:1:1000:a`, `a:1:1000:-` | `rejected unknownDependency` | `unmeasured` | 0 | |
| none | `a:18446744073709552:1000:-` | `rejected overflow` | `unmeasured` | 0 | |
| none | `a:18446744073709551:1000:-` | `scored 18446744073709551000 18446744073709551` | `unmeasured` | 0 | |
| none | `podman-orchestration.R3:1500:1000:-` | `scored 1500000 1500` | `unmeasured` | 0 | |
| none | `a:1500:1000:-`, `b:2000:400:a`, `c:500:1000:b` | `scored 2500000 4000` | `unmeasured` | 2000 | |
| none | `d:1000:0:-`, `b:1000:1000:d`, `c:1000:1000:d`, `a:1000:1000:b,c` | `scored 0 4000` | `unmeasured` | 1000 | |
| none | the same with `d:1000:1000:-` | `scored 4000000 4000` | `unmeasured` | 0 | |
| `lemma 0000000000000007 0000000000000007 1000 1000 -`, `thm:1000:1000:lemma` | `lemma 00000000000000a8 0000000000000007 1000 1000 -`, `thm:1000:1000:lemma` | `scored 0 2000` | `refined` | 1000 | |
| that current ledger | `lemma 00000000000000a8 00000000000000a8 1000 1000 -`, `thm:1000:1000:lemma` | `scored 2000000 2000` | `same` | 0 | |
| `a:1:0:-` | `a:1:1000:-` | `scored 1000 1` | `same` | 0 | |
| `a:1000:1000:-`, `b:500:0:-` | `b:500:0:-`, `a:1000:1000:-` (**reordered**) | `scored 1000000 1500` | **`same`** | 500 | |
| `a:1000:1000:-`, `b:500:0:-`, `c:500:0:a,b` | `b:500:0:-`, `a:1000:1000:-`, `c:500:0:a,b` | `scored 1000000 2000` | `same` | 500 | |
| `a:1000:1000:-`, `b:1000:0:a` | `a:1000:1000:-`, `c:333:0:-`, `d:333:0:a`, `b:334:0:a,c,d` | `scored 1000000 2000` | `refined` | 334 | `b 1000→334` |
| `a:1000:0:-`, `b:1000:0:-` | `c:1000:0:-`, `a:500:0:c`, `b:500:0:c` | `scored 0 2000` | `refined` | 1000 | `a 1000→500`, `b 1000→500` |
| `a:900:0:-` | `c:300:0:-`, `b:300:0:c`, `a:300:0:b` | `scored 0 900` | `refined` | 300 | `a 900→300` |
| `hard:1000:0:-` | `easy:999:1000:-`, `hard:1:0:easy` (**regression**) | `scored 999000 1000` | **`replanned`** | 1 | `hard 1000→1` |
| `hard:1000:0:-` | `easy:999:1000:-`, `hard:1:0:-` (**regression**) | `scored 999000 1000` | **`replanned`** | 1 | `hard 1000→1` |
| `hard:1000:0:-` | `easy:999:0:-`, `hard:1:0:-` | `scored 0 1000` | `replanned` | 999 | `hard 1000→1` |
| `hard:1000:0:-` | `easy:999:0:-`, `hard:1:0:easy` (Q6, step 1) | `scored 0 1000` | `refined` | 999 | `hard 1000→1` |
| that current ledger | `easy:999:1000:-`, `hard:1:0:easy` (Q6, step 2) | `scored 999000 1000` | `same` | 1 | |
| `a:1000:0:-`, `b:1000:0:-` | `c:1000:0:-`, `a:1:0:-`, `b:999:0:c` | `scored 0 2000` | `replanned` | 1000 | `a 1000→1`, `b 1000→999` |
| `a:1000:1000:-`, `b:1000:0:-` | `a:1000:1000:-` | `scored 1000000 1000` | `replanned` | 0 | `b 1000→0` |
| the same | `a:1000:1000:-`, `c:1000:1000:-` | `scored 2000000 2000` | `replanned` | 0 | `b 1000→0` |
| `a:900:0:-`, `b:100:0:-` | `a:100:0:-`, `b:900:0:-` | `scored 0 1000` | `replanned` | 900 | `a 900→100` |
| `a:1000:0:-`, `b:1000:1000:a` | `a:1000:0:-`, `b:1000:1000:-` | `scored 1000000 2000` | `replanned` | 1000 | |
| `a:1000:1000:-` | `a:500:1000:-`, `b:500:0:-` | `scored 500000 1000` | `replanned` | 500 | `a 1000→500` |
| empty; or `a:0:1000:-`; or `garbage` | `a:1:1000:-` | `scored 1000 1` | `unmeasured` | 0 | |

Parse refusals (each is line 1 unless stated):

| Input | Refusal |
|---|---|
| `a Z Z 1 1000` (five fields); `a Z Z 1 1000 - x`; two spaces between fields; a leading or trailing space; a tab as separator; `# a comment`; `a:1:1000:b c` | `fieldCount` |
| a valid line, an empty line, then `b Z 1 1000 -` | `fieldCount`, line 3 |
| id `a/b`; id `é`; id `-`; an id of 97 characters (96 is accepted); deps `b,` or `b,,c`; a line ending in `\r\n` | `badId` |
| a hash of 15 or 17 digits; `00000000000000AB`; `000000000000000g` | `badHash` |
| id `a/b` together with hash `xyz` | `badId` (the id is checked first) |
| weight `+1`, `-1`, `1.5` or `18446744073709551616`; credit `0x10` | `badNumber` |
| weight `18446744073709551615`; weight `007` | accepted by the parser |
| credit `1001`; credit `1500` on the second line | `creditRange`, line 1; line 2 |

## 7. Open questions

For the maintainer:

1. Are these choices acceptable: hashes in lower case only; the id `-` reserved; `\r\n` refused;
   a credit above 1000 refused, not clamped; leading zeros in numbers accepted?
2. A dropped item appears in `donors` as kept 0. Is that the wanted output, or a separate list?
3. Do the spec credits really total 1.10? If so the specs plug-in must cap its sum at 1000.

For the operator:

4. Is the two-step trap (Q6) acceptably handled by showing it, with equal shares a plug-in rule?
5. Should the dashboard show a `refined` step in which a closed item reopened as "reopened"?
6. Should `lean/Ledger/Core.lean` join a Lake library and the gate? No build covers it today.
