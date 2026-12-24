# CentiColon as measured on the Tillandsias repository

Read from git history of the Tillandsias runtime repository (commits below) and of tillandsias.org ("site"), on 2026-12-24, by the
host's methodology agent, relayed to this project. Not re-run here: every number is a recorded value, with its source. The model
and its theory: `research/lean/centicolon-model.md` (branch `work/4034-ccln`), tillandsias.org `docs/matrix/level-5-phd.md`.

## Era 1, 2026-05-07 to 2026-08-09: the local-CI weighted residual dashboard

- Source: `docs/convergence/centicolon-dashboard.json`, `history[]` (last version d374eec9e, deleted in f15d56e4a); the full series is
  site `docs/metrics/series.jsonl` (site 0d1c4be): 1063 rows over 234 releases.
- First row R = 380 of 700; peak R = 570 of 1010 (2026-05-14); last committed R = 100 of 990, 89.9 % closed (2026-08-09).
- The denominator moved between 120 and 1250. R reached 0 often (the passing runs), but the raw residual **rose 144 times under an
  unchanged denominator**. The site's own note: "not a monotone descent".

## Era 2, from 2026-09-26: the requirement-obligation grader

R equalled the denominator in every sample (satisfied = 0): 1409 (09-26, `plan/loop_status.d/20260926t140819z-*`), 1467 (09-28),
1470 (10-02), 1515 (10-09), 1529 (10-13), 1574 (11-11, `plan/issues/level5-obligation-defects-2026-11-11.md`, 329163316; traced = 5).
**R grew only because obligations were added.** Nothing recorded after 2026-11-11.

## Where it misled

- The grader printed `ok:` at R = 1529 with traced = 0, and a dashboard charted that zero as its headline. Fixed: an unmeasured
  grade is shown as a gap (683d56629); the headline is the latest release-cut grade (18f57314e).
- Four executed over-crediting counterexamples (research: `plan/issues/centicolon-transient-work-scope-research-2026-09-27.md`;
  fixed 97f6b2c43, 2026-12-13): one pass credited every scenario under a requirement; a pass with no digests gave R = 0; a pass on
  the wrong subject was credited; a later Windows PASS masked an earlier Linux FAIL.
- The ratchet quietly lowered its baseline after a lost credit, so a loss was reported once and then forgotten (47c6f3ffb).
- The dashboard rewrote itself on every run, which made the full CI unpassable (d860ed3b5).

## Retraction (site 46969b7, 2026-09-28)

- Addendum, `docs/audit/2026-09-28-centicolon-guarantee-addendum.md`: "CentiColons operationalize declared evidence debt; they do not
  yet establish enforced monotonic reduction ... A non-increasing residual may plateau."
- Retraction, `issues.d/20260928T170748Z-centicolon-guarantee-retraction-*`: "Withdraw the published claims of current enforcement,
  fixed-point completion, integrated invariant grading and an unmeasured milliseconds guarantee." The original claim had been
  "an enforceable ranking metric".

## What changed behaviour

Thin, said plainly by the source: no commit cites an R value as the reason for feature work. The score mostly drove fixes to its own
instrument, and then its retirement: the committed dashboard was retired by the operator's ruling on 2026-11-09 (f15d56e4a); the
site's charts in site ab9b8d5.

## The method files

- `methodology/proximity.yaml` (S1, the design): read only by `check-evidence-credit-sum.lua` (a gate step), which checks that the
  credits sum to 1.00. Whether any grader applies its weights is not verified.
- `methodology/math-foundations.yaml` (d40b43c4e, 2026-05-04): cited in comments; `obligation.rs` mirrors its seven-state chain by
  hand; nothing parses it.
- `methodology/litmus-centicolon-wiring.yaml`: parsed by nothing.
- While the operator has not ruled which object is "the score" (A1), the code is canonical for measured claims: `obligation.rs`
  `centicolon_function` (S2), with `scripts/lua/centicolon-grade-observed.lua` (S3) as the advisory grader.

## Not measured

An Era-2 R per stable release; macOS and Windows grader runs; per-release Era-1 values from 2026-05 to 07 (not enumerated).
