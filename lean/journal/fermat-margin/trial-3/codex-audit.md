# Trial 3 independent machine audit

Codex examined commit `23d7b9a` for the Fermat's margin work in [the plan](../../../../plan/fermat-margin.md). This is an automated check. Human review remains open.

## Scope of the claims

* `Trial3/Cube.lean` closes `Trial.FLT 3`. Unfolding `Trial/Reduce.lean` gives arbitrary signed integers x, y, z, each nonzero, and excludes x³ + y³ = z³. Dropping the nonzero condition on z would admit (1, −1, 0). No coprimality assumption remains on the final theorem.
* `Trial3/SophieGermain.lean` requires p and 2p+1 prime, p different from 2, and none of x, y, z divisible by p. This is the first case only. The hypotheses are inhabited, for example p = 3 and x = y = z = 1. The library's EPrime requires p > 1 and restricts every divisor to 1 or p.
* The cube proof passes `eulerCube` to trial 2's conditional reduction. Positivity and parity of the cube root are derived before descent. The finite cross-check in [codex-boundaries.py](codex-boundaries.py) found witnesses for all 214 signed triples through s = 400, including the two with q = 0. It enumerates possible roots independently via their norm. Coprimality is essential. For (p, q, s) = (14, 7, 7), the norm is 343 and p + q is odd, yet the formula for q is a multiple of three.
* The two extra library statements are Fermat's claims from 1640 and 1654. The historical interpretation depends on accepting them as inputs. See the registration in `trial-3/README.md` at the audited commit.

## Checks and remaining risk

I read the two entry files and recursively expanded their project imports in dependency order, once per module, wrapping each body in a section after importing Mathlib. Lean 4.37.1 elaborated the combined source. For each of `flt_three`, `sophie_germain`, `eulerCube` and `odd_prime_divisor_form` in `LeanBoard.FermatEra.Trial3`, `#print axioms` returned only propext, Classical.choice and Quot.sound. This check does not assign board status.

Separately, I checked the shared compiled modules. Removing all prefix rules yielded 131 names for Cube and 109 for SophieGermain. Their union in [codex-prefix-uses.txt](codex-prefix-uses.txt) contains 135 distinct names, including 26 NormNum names. Neither module required `Mathlib.Meta.NormNum.isInt_emod`. To reproduce from the trial commit with the supplied list available, run from the repository root after building both modules.

```sh
sed '/^prefix /d' lean/FermatEra/allowlist.txt > lean/.lake/trial3-audit.txt
cat lean/journal/fermat-margin/trial-3/codex-prefix-uses.txt >> lean/.lake/trial3-audit.txt
for module in Cube SophieGermain
do
  (cd lean && lake env lean --run EraCheck.lean "LeanBoard.FermatEra.Trial3.$module" .lake/trial3-audit.txt)
done
```

Both passed, with 400 and 317 foreign constants respectively. This list measures usage under the existing plumbing and library exemptions. It needs historical review before adoption. It does not cover unrelated trials.

Two prospective checker gaps deserve regression tests.

1. The NormNum prefix admits variable arguments. In Mathlib's `Tactic/NormNum/DivMod.lean`, `isInt_emod` takes evidence of a quotient, reconstruction and remainder bound. It does not require literal terms. Review exact dependencies before widening a list.
2. In `lean/EraCheck.lean`, the local declaration walk collects type and value dependencies without rejecting an axiom declaration. A local axiom of type True has no body to traverse. Reject local axiom declarations explicitly and test the final axiom closure independently of historical permissions. The four closures checked above showed no extra axiom.

## Independent judge data

The companion `lean/FermatEra/judge/set-codex.jsonl` has ten groups, each with two faithful formulations and two planted errors. Some errors are true but change the requested statement. The labels measure translation fidelity. I checked each statement separately with the same Mathlib import and placeholder body as `scripts/judge.lua`. All 40 elaborated. No model judge was run. The current runner reads `set.jsonl` by default, so select the new data explicitly when integrating it.
