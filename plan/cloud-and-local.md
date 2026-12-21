# Cloud models and local models: who does what, and how another forge joins

Status: plan, 2026-12-20, written by the coordinator after the first swarm (`lean/journal/swarm-1`).

## 1. What we learned, in counts

- Local models (BFS-Prover 7B, Kimina 8B) on the 17 open lemmas of Erdős 269 and 835: about 940,000
  tokens and 0 lemmas. Lean's own tactics: 1 lemma. Four more local models on a laptop: 0 of 80
  attempts on lemmas with known proofs.
- One cloud agent (Claude Sonnet) as a planner: about 170,000 tokens in about 11 minutes, and a complete
  proof handed in for all 16 open lemmas; Lean accepted 10 at once, and 6 wait for lemmas they import.
- The harness did its part every time: every answer was checked by Lean against a locked statement,
  the axiom check and the kernel replay, and every result names who found it.

So the cloud is the prover we have today, and the forge is what makes its work trustworthy. The local
models are not yet useful as provers at this level. Section 3 says how we try to change that.

## 2. The roles

| Role | Who | Why there |
|---|---|---|
| Planner: split a problem into lemmas, write outlines with `sorry` holes | cloud | needs breadth and Mathlib knowledge |
| Prover of hard lemmas | cloud | the only one that closes them now |
| Prover of small holes (one inequality, one divisibility fact) | local first, cloud after N failures | cheap, and the test of whether local models help |
| Refuter: try small values against every hole before anyone spends tokens | local (Lean, no model) | CentiLEAN: a false hole ends its plan early |
| Name lookup in repair rounds | local (lemma finder index) | most local failures are invented Mathlib names |
| Checker: statement lock, axioms, kernel replay | local, and only local | the trust does not depend on which model wrote the proof |
| Coordinator: claims, merging, CentiLEAN record, releases | one forge at a time | one place decides what counts |

A model's vendor does not matter to the trust model: Claude, Codex, Gemini or a local model hand in
Lean text, and only `scripts/check_proofs.lua` decides. The vendor matters only for credit and counts.

## 3. Three arms, one experiment

To learn whether local models help, run the same lemma set three ways, each on its own branch, with
the same Lean budget and the same locked statements:

- **A. Cloud alone.** One cloud agent proves the lemmas, as in swarm-1.
- **B. Local alone.** The swarm with the lemma finder on and CentiLEAN steering (pick by estimate +
  failures, refuter before attempts).
- **C. Cloud plans, local fills.** The cloud writes outlines only (holes allowed, no complete proofs
  for this arm); local workers prove the holes; the cloud is called again only for a hole that failed
  N times locally.

Measured per arm: lemmas closed, wall time, cloud tokens, local tokens, Lean seconds, plans refuted.
Arm C is the claim to test: fewer cloud tokens for the same lemmas closed. If C closes as much as A
with clearly fewer cloud tokens, the local fleet earns its place. If not, we say so.

With several cloud tools available, arm A and arm C can each run once per tool (Claude Code, Codex,
Antigravity), in separate forges, on the same lemmas. That also compares the tools, counted the same way.

The lemma set has to be new to every arm: lemmas already proved on any branch are out. Next sets: the
lemmas of the next problems split by a planner (candidates: `mathlib-sperner`, then the Navier-Stokes
ladder of known theorems in `plan/roadmap.md`).

## 4. How another forge joins (Codex, Antigravity, or another Claude)

Another forge cannot reach this forge's working files, so everything goes through git. The rules for
any agent are in `AGENTS.md` section "Joining the proof work". In short:

1. Fetch `dev` (the integration branch) and branch from it: `work/<4 digits>-<4 letters>`.
2. Claim lemmas: add `lean/journal/claims/<Problem>__<Lemma>.json` with the arm, tool, model and an
   expiry two hours ahead, commit and push at once. A claim is advice, not a lock: Lean decides, and a
   duplicate proof is only wasted effort.
3. Edit only `lean/LeanBoard/Proofs/<Problem>/<Lemma>.lean`. Never a statement, a definition, a lock,
   `lean/reviews.json` or a generated file.
4. Check locally: `cd lean && lake env lean LeanBoard/Proofs/<Problem>/<Lemma>.lean` has no error and
   no `sorry`, and `#print axioms` shows at most `propext`, `Classical.choice`, `Quot.sound`. Then the
   full `lua scripts/check_proofs.lua` before asking for a merge.
5. Commit with these trailers, so the journal can count it: `Prover-Tool: <tool>`, `Prover-Model:
   <model name as the tool reports it>`, `Arm: A|C`, plus the tool's own attribution lines. An outline
   with holes (arm C) is committed in the same file with `sorry`, and `Arm: C`.
6. Push the work branch and tell the coordinator (a message, or the operator). The coordinator re-runs
   the checker, merges, records counts in the journal and credits the tool and model.

Never in a commit: prompts, transcripts, host names, user names, paths, keys. `lua scripts/journal.lua
lint` checks the journal for private data before every push.

## 5. What the coordinator builds for this

1. The claims folder and a `scripts/claims.lua` that lists open lemmas, live claims and expired ones.
2. An importer: an outline with holes from a work branch becomes a replay file for the local swarm,
   so arm C runs without the outside forge knowing the swarm's working files.
3. Journal counts per arm, tool and model, read from commit trailers and `attempts.jsonl`; the site's
   progress page shows them.
4. CentiLEAN steering in the swarm (in progress: `scripts/centilean.lua`).

## 6. Which cloud tools

Decided on 2026-12-21: Claude on the whole set, Codex and Antigravity on five shared lemmas (`plan/mathlib-access.md`,
section 6). Sperner is out as a test set: it has a public Lean proof (`plan/sperner.md`). The next set is not chosen yet. Each tool's terms
and sign-in stay with the operator; a forge never signs in or accepts terms on its own.
