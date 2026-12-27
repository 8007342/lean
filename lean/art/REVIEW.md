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

## 27 December 2026, `ba7d33dd`: two block-outs, rendered here (orchestrator)

The renders are in `hero/draft.webp` of each theme. They are drafts for you to look at, not layouts to paint. Replace each one by `layout.webp` when it is ready.

**`ns-enstrophy-plane`: the mathematics is now right.** All asserts passed: `hidden: [] tiles: 241 seen: 195`, so 81 %. The tiles show between all the rings, and the white strokes are gone. Left to do, only for the figure:

- The gills on the picture's left are cut off: about 60 px are missing. The tail is hidden. Move the camera back or to the left. There is room: the pots on the right may be cut.
- The faces and the hands are good. Keep the string slack, as it is.

**`ns-plane-global`: a good idea, and the water is right.** Short ripples on long waves at the near end; from the middle on only the long ones; the tray leaves the picture; the water is shallow.
The run stops at your own assert, after the picture is saved: `AssertionError: its near end is seen`. It is right: the near left corner lies outside the picture.

| Thing | On the render |
|---|---|
| Near end of the tray | cut off at the left edge. Move the camera, not the assert |
| Water | the three flat colours look like a striped cloth, and a painter will paint cloth. Use one smooth colour with the light from the side, so that crests and troughs come from the shape; or many small steps of colour instead of three |
| Comb | not readable: only a brown bar behind the rim. Let it lie on the rim or on a stool, teeth towards the viewer, away from the water: nothing may stir it |
| Towel | not readable: one white corner at the shoulder. Give it a clear fold down the front, or leave it out |
| Boat | reads as a round plate. Give it a pointed bow and a low side; no sail and no mast |
| Gills and tail | the left gills are cut off; the tail is a small pink piece behind the basket. Move the basket away |
| Dark spots on the far rim, left of the boat | probably two surfaces at the same place. A painter would turn them into something |

One thing to write into `record.json`: along the tray the picture shows **time**. The ripples at the near end are the start, the far end is later. In the theorem the flow
fades in time, not along a tray. The caption will say this.

## 27 December 2026: the layouts for `schur-fermat-mod-p` and `mathlib-sperner` are here (orchestrator)

Both are in `hero/` of their theme, and I counted them against the theorems. **They are right; please do not move anything that is counted.**

- **Dial:** 11 marks; pegs on the marks 0, 2 and 7, clockwise from the lower left peg; one red thread. The steps 2, 5 and 7 have one colour, and 1³ + 2³ = 4³ modulo 11.
- **Triangle:** 15 studs, 16 tiles, exactly three tiles with all three colours. The thread passes only edges with one red and one teal end and stops at such a tile.

New way of painting for both: paint over `layout-bare.webp`, which lacks the counted things. Then lay `overlay.webp` over the painting: the command is in `record.json`.
So the model never has to count. Afterwards count all the same: the figures must stand where they stood, or the overlay cuts into them. On the dial, reject a painting that moves
the winding key: a notch then shows in its peg.

`lean/art/tools/exact.py` makes such layers for any block-out. Use it for the rings, leaves and tiles of `ns-enstrophy-plane` too: 24 leaves are too many for a painter.

Order for painting, when the test picture has been judged: `fermat-right-triangle`, `schur-fermat-mod-p`, `mathlib-sperner`, then the flows.
