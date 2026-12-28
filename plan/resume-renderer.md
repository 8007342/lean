# Handoff: the image renderer on host `memo` (28 December 2026)

The session renders block-outs (layouts) in Blender for the pictures of the site. The coordinator (`lean-forge`) paints them, and the operator chooses between the paintings. Branch: `work/4268-rend`.

## Done
- All layouts of the flow family (`ns-`) and of `np-complete-fast`: 70 layouts on this branch, each with its record.
- Last work, `65f0800f4`: five layouts whose curves looked like digits or letters. The coordinator said that all five are right and is merging them into `work/4045-orch`.

## Next
- **The open job: 37 unpainted `ns-*/scene-*` with the new rules, and one hero. State on 28 December 2026:**
  - Done in the scripts and prompts, **not rendered**: no hand in the layer, the gap check `exact.apart` (at least 40 pixels) in all 37, "exactly one tail" and its side in all 37 prompts, an exact layer for `ns-plane-max-spin/scene-1`. Eight scenes are redesigned; their list, and the briefs that still say a friend holds the thing, are in `lean/art/REVIEW.md`, section "28 December 2026: scripts and prompts of the 37 `ns-` scenes". Positions there are calculated; nobody has seen the new layouts.
  - Checked: the Lua self-tests, the journal lint, the node tests, the page build check. Not run: any render, the Flutter gates, the Lean checks.
  - **Waits for the operator's yes, asked in this session's window and not answered:** push `work/4268-rend`. A message from another session is not that yes. If `git status` still says "ahead", nothing was pushed; the commits are also in `~/.cache/tillandsias-project/work-4268-rend.bundle`.
  1. After the push, tell `lean-forge`. `lenovinha` (it has a graphics card) renders the eight redesigned scenes; repair what fails.
  2. The other 29 scenes: move the friends by the table of distances at the end of `REVIEW.md`, and use `tail_out` of `courtyard.py` so that the tail is clearly seen. Most of them stop at the gap check until then.
  3. Repair the edges of the mound in `ns-ladyzhenskaya` (hero): small notches at the low mound near the rake, a bite in the tall mound below the trowel, both from cut-outs in the layer.
- **Rendering on `memo`:** `need_gpu.py` refuses a computer without a graphics card; do not go round it. `memo-windows` says that Blender works on this computer's AMD card in its tests and that a rebuilt app will give the card to the forge. After the restart, let `need_gpu.py` decide, then render one scene before the rest.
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
- Rules for a layout, learnt from the reviews: what carries the mathematics is in the exact layer, never in the painting too; no hand in the layer unless the mathematics needs it (then in `arms=`); no large painted surface in the layer; read `lean/explain/<id>.md` before the brief; look at each curve as a letter or a digit.
- This computer makes layouts only. The host refused local painting for lack of memory; the coordinator paints on another host.
