# Where to pick up (2026-12-20)

Read this first in a new session, then `roadmap.md`.

1. **Local-model comparison** runs unattended from the host queue (`scripts/local_loop.sh`) and pushes to
   `work/0889-runs` after each bundle. See `lua scripts/local_compare.lua report`. If it stopped, submit it again.
2. Then both Goedel provers together: message macuahuitl-fedora "start" first, "end" after.
3. The best local model takes the 17 open lemmas: 11 of Erdős 269, 6 of Erdős 835. Commit and push each one.
4. **CentiLEAN page:** bring it up to date with the revised `centilean.md` (no `pn`, `dn` or chance for readers;
   "needs a new plan" instead of "refuted"), and keep it in step from now on.
5. The lemma finder passed its test but only tied with plain text search on held-out questions. Use both.
6. Pictures come last, after the proofs (operator): `openspec/changes/proof-shows/`, on `work/3001-site`. Harder
   problems such as Riemann need the most care: computed graphics, Blender and ComfyUI, with the characters.

The operator wants frequent commits and pushes to work branches. Only `main` deploys.
