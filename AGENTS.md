# Agents

Read [CLAUDE.md](CLAUDE.md): it is the rule set for every agent here, whatever the tool.
The short form:

- Branch discipline is in `.tillandsias/branch-discipline.yaml` (level 0 today: push
  to `main`). Once Cloudflare Workers Builds is connected, `main` deploys: raise to
  level 1 first (work on `dev`, pull requests into `main`).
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
