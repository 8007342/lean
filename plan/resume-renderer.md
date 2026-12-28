# Handoff: the image renderer on host `memo` (28 December 2026)

The session renders block-outs (layouts) in Blender for the pictures of the site. The coordinator (`lean-forge`) paints them, and the operator chooses between the paintings. Branch: `work/4268-rend`.

## Done
- All layouts of the flow family (`ns-`) and of `np-complete-fast`: 70 layouts on this branch, each with its record.
- Last work, `65f0800f4`: five layouts whose curves looked like digits or letters. The coordinator said that all five are right and is merging them into `work/4045-orch`.

## Next
- **Open job from the coordinator (not begun; only `work/4045-orch` is merged here):** check the layout and the prompt of all 37 unpainted `ns-*/scene-*` with the new rules, before they are painted. Tell `lean-forge` when the first ten are pushed.
  1. No arm in the exact layer unless the mathematics needs the hand: let the thing lie, lean or hang. An arm that must be there goes into `arms=` of `exact.layers` (dark outline of 3 pixels, clear colours).
  2. At least 40 pixels between the layer and both friends: `exact.gaps(out, name)`, called after `exact.layers`; assert it and record it.
  3. The prompt says "The axolotl has exactly one tail" and on which side; the tail is clearly seen there in the layout. (Many prompts now say "the tail almost hidden behind the table": change these.)
  4. Nothing of the layer is in `layout-bare.webp`, not even as a plain shape: `bare` must name all of `over`.
  Also repair the edges of the mound in `ns-ladyzhenskaya` (hero): small notches at the low mound near the rake, a bite in the tall mound below the trowel, both from cut-outs in the layer.
  Details: the last parts of `lean/art/REVIEW.md`. A good first step: run all 37 scripts with a wrapper round `exact.layers` that prints the gaps, the `hold-` objects and `over` minus `bare`.
- `ns-periodic-uniqueness` and `ns-space-friction-to-zero` (main pictures) are painted and good, numbers 77 and 78.
- Films and loops wait for the operator's decision on the style.
- No background jobs were running.

## How to work
- Tools: `lean/art/tools/render/`. Finished files go to `$BLOCKOUT_OUT` (default `~/.cache/tillandsias-project/blockouts`).
  1. `four.sh sheet.png <script name without blockout_>...` renders and lays out a contact sheet.
  2. Add an entry to `records.lua` (texts, seeds, prompt) and a report to `lean/art/REVIEW.md`.
  3. `publish.sh "subject" theme[/scene-n]...` writes the records, checks, commits, merges, pushes, and checks again on origin. It writes the records anew: findings about earlier paintings must be put back under `earlierLayout`.
- Blender runs as the Python module `bpy` 5.3.0 in `~/.cache/tillandsias-project/bpy/venv2`. If it is gone, make a new venv with that version.
- Seeds used so far: up to 2384 for main pictures of the older themes, 2461 to 2467 for the last ones. Take new ones.
- Rules for a layout, learnt from the reviews: what carries the mathematics is in the exact layer, never in the painting too; a hand that holds a layer thing is in the layer (`C.holding`); no large painted surface in the layer; read `lean/explain/<id>.md` before the brief; look at each curve as a letter or a digit.
- This computer makes layouts only. The host refused local painting for lack of memory; the coordinator paints on another host.
