# Where to pick up (2026-12-21, about 01:00 UTC)

Read this first in a new session, then `plan/cloud-and-local.md` and `plan/roadmap.md`.

## State

- **Erdős 1084 and 889:** kernel-checked and live on https://lean.tlatoani.net.
- **Erdős 269 and 835:** every lemma has a proof, with no `sorry` anywhere. The statement and axiom checks of
  `scripts/check_proofs.lua` pass. The kernel replay passes for every lemma module on its own, but the two top-level
  modules (`LeanBoard.Proofs.Erdos269Infinite`, `LeanBoard.Proofs.Erdos835Known`) are killed at the 16 GiB memory cap
  of Lean containers. A fix (Tillandsias #2710) gives heavy jobs 3/4 of host RAM. It needs a forge relaunch, which
  macuahuitl-fedora asks for first. **Not released yet:** do not mark them proved, and leave the modified
  `lean/check-report.json` uncommitted until the rerun.
- Who proved what: the cloud planner (Claude Sonnet) proved 15 of the 17 swarm lemmas, plus `SummableLcm`, put in
  by hand; Lean's tactics proved `EvenDerangement4`; local models proved none (`lean/journal/swarm-1/README.md`).

## Next, in order

1. After the relaunch, submit the full check as a heavy job through the queue, so it gets the larger memory:
   `queue.submit {command: ["env","CHECK_PARALLEL=1","lua","scripts/check_proofs.lua"], class: "heavy",
   idempotent: true}`. A per-module replay helper is `lean/.lake/tmp-replay.lua <Problem>`, if it survives.
2. If both are "kernel-checked": add a check step to `lean/journal/erdos-835/steps.json`, and write
   `lean/explain/erdos-269-infinite.md` and `lean/journal/erdos-269/steps.json` in the style of 835. Run the gates
   in CLAUDE.md section 2, the export, then merge `work/0889-runs` and `work/3001-site` (progress page, e8cfb28 or
   later) into `dev`, and release `dev` into `main`.
3. The swarm loop (`scripts/swarm_loop.sh`, queue ticket q3f5d00020) ends at 2026-12-21T18:00Z, or after 3 idle
   bundles. There are no open lemmas now, so it will stop by itself.
4. Embedding benchmark (`scripts/embbench/`): with 14 questions, the 4B embedder ties the lemma finder. The 8B run
   was started on the CPU at 23:10 UTC. If it finished, add its row to `scripts/embbench/README.md` and tell
   macuahuitl it can unload Qwen3-Embedding-8B-GGUF. More questions come from every new invented name.
5. Local Experts: a fixed embedding endpoint and a new index come with the relaunch. A Mathlib tier is filed with
   macuahuitl. Until then: `TILLANDSIAS_EMBED_ENDPOINT=http://inference:13305/api/v1 tillandsias-plan experts-retrieve "<q>"`.
6. Then the three-arm experiment of `plan/cloud-and-local.md` on fresh lemmas (next problems: `mathlib-sperner`,
   then the Navier-Stokes ladder). CentiLEAN (`scripts/centilean.lua`) steers the swarm. Build the claims lister
   and the outline importer first.

The operator wants frequent commits and pushes to work branches. Only `main` deploys, at milestones, after the gates.
Pictures come last.
