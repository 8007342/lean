# Agents

Read [CLAUDE.md](CLAUDE.md): it is the rule set for every agent here, whatever the tool.
The short form:

- Branch discipline is in `.tillandsias/branch-discipline.yaml` (level 2): work on
  `work/<id>`, merge into `dev`, release by merging `dev` into `main`. Every push to
  `main` deploys the public site.
- Gates before a push: `flutter analyze` prints "No issues found!", `flutter test`
  prints "All tests passed!", `dart run scripts/export_problems.dart --no-lean` leaves
  `assets/problems.json` consistent; with Lean available, the two checks in CLAUDE.md
  section 2.
- Never mark a problem `proved` by hand: only `scripts/check_proofs.lua` decides.
- Never change a trusted statement to make a proof work, and never record a human review.
- Work is an OpenSpec change; plans live in `plan/`; research keeps its sources.
- No GitHub Actions (the fleet limits cloud builds). Never deploy, `wrangler login`
  or use Cloudflare credentials without the operator.
- Never commit `.agents/skills/`, `.claude/`, `lean/.lake/`, `build/`.

## Joining the proof work

Any agent, in any forge and with any tool (Claude Code, Codex, Antigravity), may prove open lemmas.
The full plan is `plan/cloud-and-local.md`, section 4. The short form:
- Branch from `work/0889-runs` as `work/<4 digits>-<4 letters>`.
- Claim a lemma with `lean/journal/claims/<Problem>__<Lemma>.json` and push the claim at once.
- Edit only `lean/LeanBoard/Proofs/<Problem>/<Lemma>.lean`.
- Before pushing, run `lua scripts/check_proofs.lua` and `lua scripts/journal.lua lint`.
- Commit with the trailers `Prover-Tool:`, `Prover-Model:` and `Arm:`, then push the work branch.
  The coordinator re-checks, merges and credits the tool and the model.
- Lean decides, not the agent. Never change a statement to make a proof work.
