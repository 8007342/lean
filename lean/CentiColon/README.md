# CentiColon: a core-Lean model

`Core.lean` formalizes CentiColon, Tillandsias' bounded ranking over residual spec obligations,
following `research/lean/centicolon-model.md` (branch `work/4034-ccln`) and the fixed-point
section of the level-5 methodology document. Core Lean only, no Mathlib; it reuses nothing from
`CentiLean`. Nothing here was run against the Tillandsias repository.

## Rebuild

```sh
cd lean && lake env lean CentiColon/Core.lean
```

It should exit 0 with no warnings, and print `#print axioms` for 54 theorems. Each uses at most
`propext`, `Classical.choice` and `Quot.sound`. There is no `sorry`, no `native_decide` and no
`axiom`. No lakefile entry is needed (CentiLean is built the same way).

## Proved (theorems; "by construction" is marked in the file)

- The numbers: `earned_le_denom`, `residual_add_earned`, `fullyClosed_iff` (needs positive
  weights), `R_eq_residual_unit` (S3 is S2 with unit weights).
- Order: `earned_mono` and `residual_anti` inside a regime (`Le` implies `Comparable`),
  `lower_mono` (the rungs lift through the bar).
- Product of chains: `product_height` (height exactly `6 * n`).
- Refinement: `step_inflationary`, `step_mono` (only with `NoForbids`), `refine_reaches_fixed`
  (bound `n ≥` number of obligations), `refine_sound`, `refine_least`, `chain_not_finished` (a
  chain of `n + 1` rules is not reported fixed by `refine n`), and `closed_is_fixed_for_score`.
- Theorem 3 in general (`theorem3`, `theorem3_product`): stabilisation within the height, and
  the least fixed point above `x`.
- `cycle_bound`: no regression, plus a decrease within every `K` cycles, gives `R = 0` within
  `K * R(x0)` cycles.
- Scope: `intake_scope`, `tombstone_no_carry`, `ratchet_sees_intake`.
- Log: `violation_revokes`, `new_digest_opens` (closure is revocable).
- Findings B1 to B8, corrected: `closed_true`, `cannot_fail_unsound`, `derived_control_wrong`,
  `foldRank_comm` and `foldRank_idem`, `view_follows`, `stale_complete`, `guard_length`,
  `take_short`, `closed_le_ok`, `no_decoder`, `samples_agree`, `saw_limb`, `across_reset`,
  `refute_exists_iff`, `instance_refutes_forall`.
- Shortcomings: `add_closed_inflates`, `split_closed` and `split_open` (C4), `no_probability`
  (C5), `scoreChecks_two_rungs` (C6), `score_ignores_events` (C10).

## Refuted (50 `example`s; a comment saying "fails" marks each naive claim)

Each naive claim of B1 to B8 has one. So do C1, C3, C4, C5, C6, C7 (a fixed point is not
closure), C8 (`forbids`, intake, two histories), C9, C11 (the clamp) and C12. From the PhD
document: idempotent does not imply monotone (`0 ↦ ⊤`); idempotent does not imply
inflationary; `R = 10` forever under non-increase alone; identity of indiscernibles fails for
the residual. One more: D4 is a preorder, not a partial order, because `pending` and `refuted`
sit below each other.

## Assumed (OUTSIDE THE MODEL: hypotheses, never discharged)

- `Sound c P` (C2): a check's `ok` implies its property. It is used by `closed_true` and
  `sound_ok`.
- `Honest checks log w` (C3): every record is what its check returns in the world. It is used by
  `closed_true`.
- C10: no scorer reads events. This is the parameter `pen = 0` of `earnedA11`.
- C12: whether an edit keeps an id. The model shows `rename` and `tombstone` side by side and
  cannot decide between them.
- The hypotheses of `cycle_bound` (no regression, progress within `K`) are about the project.
  Nothing establishes them.
- The 64 of `Refiner::refine` is the parameter `n`. The 65-rule case, first Derived from the code, was
  confirmed on 2026-12-24 by an executed test in the Tillandsias repository (`Unstable { bound: 64 }` for a
  65-rule chain) and fixed there in PR #2787 (the bound is now `rules.len() + 1`). The formalization found it.

## A-choices each result needs

The defaults below that answer an operator question were approved by the operator on 2026-12-26, as relayed by the host session.
Question 4 (may the page name the 65-rule case): yes, now that a test has confirmed it. Question 6: the replay stays synthetic, and says so,
until someone supplies a real sequence of records.

| Choice | Default here | Results that depend on it |
|---|---|---|
| A1 (operator question 1) | S2, with S3 as its unit case | every score theorem; `owed` shows S2 and S3 disagree |
| A2 | abstract ids | all |
| A3 (operator question 2) | status layer, with the chain as D5 | section 4; the powerset counterexample |
| A4 | closed means `status = .closed` | all; `closedS2` and `closedS3` differ |
| A5, A6 | not modelled (A5 only as the cap/penalty pair) | C11 |
| A7 (operator question 5) | `skip` stays open and in the denominator | `settle`, `closed_le_ok`, the replay |
| A8 | no penalty (`earnedA8 0`) | the score theorems |
| A9 | fixed id set; `intake` is separate | section 5; `stepGen` leaves the regime |
| A10 | a one-state scorer is blind to scope | C8 (iii), `ratchet_sees_intake` |
| A11 (operator question 3) | penalty 0 | `score_ignores_events` |

`stale_complete` holds when `stale` reports that it finished. Termination within `ids.length`
rounds is not proved. The replay in section 14 is synthetic (operator question 6).
