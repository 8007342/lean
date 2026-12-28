# Handoff: the image renderer on host `memo` (28 December 2026)

The session renders block-outs (layouts) in Blender for the pictures of the site. The coordinator (`lean-forge`) paints them, and the operator chooses between the paintings. Branch: `work/4268-rend`.

## Done
- All layouts of the flow family (`ns-`) and of `np-complete-fast`: 70 layouts on this branch, each with its record.
- Last work, `65f0800f4`: five layouts whose curves looked like digits or letters. The coordinator said that all five are right and is merging them into `work/4045-orch`.

## Next
- **The open job since 28 December 2026: main pictures (hero, 1600 x 1000) for old pages, asked by `lean-forge`.** The briefs are in `openspec/changes/proof-format/data/art-inventory.json`. Publish in groups of four or five and send the commit id. The old pictures stay until the operator prefers a new one.
  - The 22 layouts of 28 December 2026: 19 are pictures 155 to 173 and wait for the operator, two come with the page of `sat-in-np`, and `knight-tour/scene-2` (repaired) waits for the next painting window.
  - The operator has answered on pictures 110 to 173 (told by `lean-forge`, 28 December 2026); the style stays. **The six second scenes** of `kings`, `fibonacci-nim`, `lattice-polygons`, `anning-erdos`, `conway-soldiers` and `bonse` are rendered. `lean-forge` checks them; they get painted with `knight-tour/scene-2`.
  - The second six (`scene-2` of `mathlib-sperner`, `hidden-orchard-squares`, `prime-polynomial`, `reduction-to-p`, `schur-fermat-mod-p`, `erdos-889-v0-gt-1`) are rendered too, seeds 2597 to 2620. `lean-forge` checks them. A painting window wants about 20 sets.
  - The third six (`scene-2` of `mertens-first`, `loomis-whitney`, `np-union`, `np-complete-fast`, `zeta-zeros-near-height`, `bar-tiling`) are rendered, seeds 2621 to 2644. With them there are 19 sets. `lean-forge` checks them and asks the host for a painting window. No more briefs before the paintings are looked at.
  - **All 19 sets are painted** (told by `lean-forge`): 32 candidates, numbers 174 to 192, wait for the operator. No layout is open. The records hold the verdicts, the seeds and the prompts really used; `records.lua` still has the first prompts, so do not run `publish.sh` for these 19 without putting the verdicts back.
  - Films wait: the operator has not answered on their style and speed.
  - For a new brief: write it in `art-inventory.json` first and let `lean-forge` check it against the proof before you build the layout.
  - Light stripes on a wall or hedge, or a faint extra shadow: pass `False` as the fourth value of the camera in `hero.run`. Put only what must be measured in `every`; each name costs one render.
  - Pattern: `blockout_mertens_first.py` with `hero.run`. Read the Lean statement in `lean/LeanBoard/Statements/` before writing `says`. If a hero had paintings, put its `rejected` back under `earlierLayout` after `publish.sh`.
- **The open job: the unpainted `ns-*/scene-*` with the new rules, and one hero. State on 28 December 2026:**
  - Done: the eight redesigned scenes are rendered, looked at and published (table in `lean/art/REVIEW.md`, section "the eight redesigned `ns-` scenes are rendered"). `lean-forge` reviews them, then paints.
  - The other 29 are split by `lean-forge`. `lenovinha` does 20 on `work/4271-lnvo` (alphabetical from `ns-plane-frictionless/scene-1` to `ns-start-decides/scene-1`, without the eight).
  - Done too: the nine scenes of `memo` (table in the last section of `REVIEW.md`). `lean-forge` checks five of them against the pages, because the camera or a holder changed.
  - Those nine are approved too; all 37 `ns-` scenes have a right layout.
  - The mound of `ns-ladyzhenskaya`: the repaired layout is a separate item, `ns-ladyzhenskaya/hero-clean`. **Waits for the operator:** `hero-clean` is painted and will be offered as another version of the chosen picture 45.
  - `ns-comes-to-rest/scene-1` is repaired (both glasses in the layer) and painted well.
  - Then nothing more until `lean-forge` has judged the paintings.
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
- Seeds used so far: up to 2384 for main pictures of the older themes, 2461 to 2644 for the last ones. Take new ones.
- Rules for a layout, learnt from the reviews: what carries the mathematics is in the exact layer, never in the painting too; no hand in the layer unless the mathematics needs it (then in `arms=`); no large painted surface in the layer; read `lean/explain/<id>.md` before the brief; look at each curve as a letter or a digit.
- Rules for a prompt, from `lean-forge` (28 December 2026): say what is there, not what is missing. "No tail on the other side" makes stray tails, and "no rain" makes rain. Write "The tail of the axolotl is on the left side of its body in the picture", and name an empty place ("bare planks"). `TAIL` and `NO` in `records.lua` say it this way since 28 December 2026; the records of scenes in the queue keep the prompt they have.
- An empty stretch of water attracts a swimmer: with "pool" and "water" in the text the painter put a tail into it six times of six. If the water is not the point, describe the surface that one sees ("a flat mosaic of blue glazed tiles in a marble frame").
- `git fetch` reads a mirror, and it can be some minutes behind GitHub, in both directions. If a commit named in a message is missing, compare with `git ls-remote https://github.com/8007342/lean.git`, wait a little and fetch again.
- From the paintings of 28 December 2026, evening: seen from high above, a robot shows its back, and the painter puts a tail or a wheel there. Place it behind the things, where the camera sees its front. "A smooth machine with a round back" became a wheel on the back; "a smooth plain back" may be better. A wide bare place beside small friends attracts a third figure: "The axolotl and the robot are the only two figures", and "down to the lower edge, one even area". Do not write that a friend stands "far back near the wall, small": that made a second, tiny one.
- From the 19 second scenes: with an empty floor or lawn in front, the painter often makes the axolotl too large, so that it stands in the mathematics, or adds a second one (ten scenes needed a repeat). **For a scene without a table, put one plain shape under the exact things** (a cloth, a bed of earth, a slab; one colour, no detail), in the layout and also in `layout-bare.webp`, and name it in the prompt. It helped in six of seven scenes. Do not write about the feet of the axolotl: that made loose feet at the edges.
- A thing that carries a part of the exact layer (a glass with streaks) belongs in the layer as a whole: the painter moves it by some pixels.
- This computer makes layouts only. The host refused local painting for lack of memory; the coordinator paints on another host.
