# Reviews of the artwork

Two writers: the forge that paints reports, the orchestrator answers. New entries at the end. The operator decides; "recommended" is not "chosen".
Each picture gets one of these: **right** (the mathematics holds), **repaint** (with the reason), **recommended** (right, and the best of its batch).

## 27 December 2026, before the first batch (orchestrator)

Five briefs in the inventory were wrong and are corrected. If you have begun with the old words, start those again:

- `ns-enstrophy-plane`, hero: the leaves spiralled inward. That is a drain, and the fluid of the theorem has none. Now they lie on closed rings.
- `p-in-np`, scene 2: the fenced group was smaller than the wall, which says that P and NP differ. That is not settled. Now a curtain hides the question. A
  question mark was also a sign, and signs are not allowed.
- `schur-fermat-mod-p`, hero: the pegs had places that do not fit the proof, and 13 marks are more than a painting can count. Now 11, drawn exactly.
- `fermat-right-triangle`, hero: the triangles must not be scaled copies.
- `mathlib-sperner`, hero: "an odd number of tiles" was left to chance. Now there is a computed layout.

## 27 December 2026, `e8ba08da`: block-out of `ns-enstrophy-plane` (orchestrator)

I read the script and rendered it here (Blender, 40 s, all asserts passed). **The mathematics of the whirl is right. Repair one fault, then it is ready to paint.**

| Must be true | On the render |
|---|---|
| One whirl, one paddle wheel | yes |
| Leaves on closed rings, no spiral, no drain, no spring | yes: 5, 8 and 11 leaves on three circles with one centre |
| Nothing stirs the water | yes: the string hangs slack, no hand touches the water |
| The water is shallow, the tiles show through everywhere | **no: not one tile is visible** |

1. **The tiles.** The solid `drum` ends at 0.38, but the bed ends at 0.36 and the tiles lie at 0.362: the drum covers them. Let the drum end at 0.35 or lower, and check that
   no gap opens under the rim stones. Please also add a check like the one for the leaves: rays from the camera must hit tiles between the rings.
   The present check counts the tiles that were made, not those that are seen.
2. **Tlatoāni.** The gills on the left are cut off by the edge of the picture and the tail is not visible. A painting model then invents a tail, or two. Move the camera
   or the figure, so that three gills on each side and the one tail are seen.
3. **Small marks** on the outer ring near the front edge, short white strokes across the line. Look whether they are still there after 1; a painter would turn them into something.

After that: `hero/layout.webp` and `hero/record.json`, as for `fermat-right-triangle`.

**Models: a GGUF of Qwen-Image-Edit 2511 (your proposal): yes, for the test only.** Same model, Apache-2.0. Conditions:

- Paint step a (`ns-scaling`, seed 503) as `lean/art/tests/ns-scaling-503-gguf.webp`. It need not match pixel by pixel. I judge the two friends, the counts and the richness.
- The engine must take **two** pictures at once, the friends and the layout. Check this first: without it, our way of painting does not work.
- Record for every file, the text encoder and the image decoder too: repository, revision, full sha256, licence; and the engine with its version and all settings.
- No candidate before the test is judged and the files are in `lean/art/models.json`. What is installed on the host is the operator's decision, not ours.
