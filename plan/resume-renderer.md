# Handoff: the image renderer on host `memo` (28 December 2026)

The session renders block-outs (layouts) in Blender for the pictures of the site. The coordinator (`lean-forge`) paints them, and the operator chooses between the paintings. Branch: `work/4268-rend`.

## Done
- All layouts of the flow family (`ns-`) and of `np-complete-fast`: 70 layouts on this branch, each with its record.
- Last work, `65f0800f4`: five layouts whose curves looked like digits or letters. The coordinator said that all five are right and is merging them into `work/4045-orch`.

## Next
- **The open job: the unpainted `ns-*/scene-*` with the new rules, and one hero. State on 28 December 2026:**
  - Done: the eight redesigned scenes are rendered, looked at and published (table in `lean/art/REVIEW.md`, section "the eight redesigned `ns-` scenes are rendered"). `lean-forge` reviews them, then paints.
  - The other 29 are split by `lean-forge`. `lenovinha` does 20 on `work/4271-lnvo` (alphabetical from `ns-plane-frictionless/scene-1` to `ns-start-decides/scene-1`, without the eight).
  - **`memo` does nine:** `ns-clay-definitions/scene-2`, `ns-comes-to-rest`, `ns-energy-cancellation`, `ns-film-backwards`, `ns-friction-arrow`, `ns-ladyzhenskaya/scene-1`, `ns-mirror-walls`, `ns-periodic-uniqueness/scene-1` and `scene-2` (`scene-1` where no number stands).
  - In these move only the friends (table of distances in `REVIEW.md`) and use `tail_out`. The mathematics in the layer stays. If 40 pixels need it moved or made smaller, say so in `REVIEW.md`. Publish in groups of four to eight and send `lean-forge` the commit id.
  - After that, repair the edges of the mound in `ns-ladyzhenskaya` (hero): small notches at the low mound near the rake, a bite in the tall mound below the trowel, both from cut-outs in the layer.
- **Pushing:** the operator said on 28 December 2026 that work branches are to be committed and pushed often. No separate yes is needed; `main` is not covered.
- **Rendering on `memo` works:** `need_gpu.py` accepts the AMD Radeon 780M through `blender-python`. Seven scenes take three minutes, three at a time. Scripts must be inside the project.
- `ns-periodic-uniqueness` and `ns-space-friction-to-zero` (main pictures) are painted and good, numbers 77 and 78.
- Films and loops wait for the operator's decision on the style.
- No background jobs were running.

## How to work
- Tools: `lean/art/tools/render/`. Finished files go to `$BLOCKOUT_OUT` (default `~/.cache/tillandsias-project/blockouts`).
  1. `four.sh sheet.png <script name without blockout_>...` renders and lays out a contact sheet.
  2. Add an entry to `records.lua` (texts, seeds, prompt) and a report to `lean/art/REVIEW.md`.
  3. `publish.sh "subject" theme[/scene-n]...` writes the records, checks, commits, merges, pushes, and checks again on origin. It writes the records anew: findings about earlier paintings must be put back under `earlierLayout`.
- Blender runs through `blender-python` (`bpy` 5.3.0). The old `~/.cache/tillandsias-project/bpy/venv2` does not get the graphics card.
- Seeds used so far: up to 2384 for main pictures of the older themes, 2461 to 2467 for the last ones. Take new ones.
- Rules for a layout, learnt from the reviews: what carries the mathematics is in the exact layer, never in the painting too; no hand in the layer unless the mathematics needs it (then in `arms=`); no large painted surface in the layer; read `lean/explain/<id>.md` before the brief; look at each curve as a letter or a digit.
- This computer makes layouts only. The host refused local painting for lack of memory; the coordinator paints on another host.
