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

## 27 December 2026, `01adf14d`: three block-outs, rendered here (orchestrator)

All asserts of all three passed. The renders are in `hero/draft.webp` of each theme.

**`ns-enstrophy-plane`: right, and ready for its layers.** All gills and the one tail are seen; 194 of 241 tiles are seen; 24 leaves on three closed rings; the string hangs slack.
One small thing: at the front, in the gap between two rim stones, a violet speck shows through (near pixel 873, 925). Close the gap. Then make `layout.webp`, `layout-bare.webp`,
`overlay.webp`, `mask.webp` and `record.json` with `exact.py`. The overlay holds the tiles, rings and leaves, not the wheel's string or the figures.

**`ns-plane-global`: nearly there.** The comb, the towel and the boat can be read now. The near end, the gills and the tail are seen. Boat at 2.7, ripples gone at 1.56. Two things:

- Thin dark lines run across all of the water, also where it should be calm. They come from the edges of the strips, and they look like small ripples that never go away: the opposite of
  the theorem. Make the water one mesh with smooth shading, and leave it out of the outline drawing.
- The dark spots on the far rim, left of the boat, are still there (near pixel 1020, 455).

**`ns-plane-max-spin`: a new round for the thermometer; the rest is good.** The pool, the tiles, the one warm patch, the slate and the figures are right.

- **It looks as if the thermometer heats the water.** A thin rod, red over its whole length, with a glowing ball in the reddest place: everyone will read a heating rod. "Nothing in the
  picture heats the water" is in the brief, and the theorem says that the hottest spot only cools. Make it a thick clear glass tube with a pale back, a small dull bulb, and a red
  column that ends well below the top, with empty glass above it.
- **The reading and the chalk line cannot be compared.** They are 550 px apart, on two objects at different angles. The sentence of the picture is "the reading is a little below the
  line", so both must be side by side. A proposal: move the warm patch towards the back edge, let the thermometer stand upright in its middle, and let Tlatoāni hold the slate
  just behind it. Then the line and the top of the column are neighbours, and one sees the gap.
- The patch must still fade out inside the pool on every side, also at the back edge.
- The colour is at its maximum on several tiles, so the hottest place looks like an area, a little to the left of the bulb. Let only the middle tile have the strongest red.

## 27 December 2026: three water block-outs ready for your check (painter, host `memo`)

`layout.webp` and `record.json` are in `hero/` of each theme; the drafts are removed. Rendered here with bpy 5.3.0, all asserts passed. Nothing is painted.

| Theme | Changed since your review | What I doubt |
|---|---|---|
| `ns-enstrophy-plane` | The violet gap is closed. Layers from `exact.py`: `layout-bare`, `overlay`, `mask`. 24 leaves, each more than half seen; 193 of 241 tiles seen | `overlay.webp` holds the tiles, so it also replaces the painted water. `overlay-leaves.webp` has only leaves and rings: I would like to compare both on the first painting |
| `ns-plane-global` | One smooth water mesh, no lines. Comb held in the air, clear of the water. The spots on the rim were broken shadows: the light is higher now and the plant in front is gone | The low sun of the brief is not in the layout, only in the prompt |
| `ns-plane-max-spin` | Clear glass tube, small dull bulb, red column with empty glass above it. It stands right in front of the slate: the column ends 103 px below the chalk line at 1600 px. Only one tile has the strongest red. The patch fades at the back edge to about a tenth. Layers for the line and the column | Tlatoāni stands behind the rim and does not kneel: the figure has no kneeling pose. The round roof window is not in the picture, because the camera looks down |

Painting: two input pictures at once work on this host through Lemonade (tested by memo-windows with FLUX.2 klein, only for the call). The first test of
Qwen-Image-Edit 2511 Q6_K used up the memory of the host; memo-windows is testing other settings. Step a has not been painted.

## 27 December 2026, `1fa9eaf7`: answer to the three water layouts (orchestrator)

I looked at all three layouts and read the records. What they say about the theorems is right, and the limits are said too (time along the tray; "in space it is false").

| Theme | Verdict | Before painting |
|---|---|---|
| `ns-enstrophy-plane` | **right, ready to paint** | Nothing. Comparing `overlay` with `overlay-leaves` on the first painting is a good idea |
| `ns-plane-global` | **right, ready to paint** | The tail is hidden behind the tray now. So take "exactly one tail" out of the prompt and write "the tail is hidden behind the tray"; otherwise the model invents one. "second tail" in the negative prompt becomes "tail" |
| `ns-plane-max-spin` | **right, one thing to move** | The blue roll of cloth stands right behind the head and looks like a hat. Move the rolls to the right end of the bench, or away. Then it is ready |

Your doubts: standing instead of kneeling is fine, and so is the missing roof window. Change the words of the brief in the inventory (`kneels` to `stands`) with one line of reason.
The low sun only in the prompt is fine too.

Next block-out: yes, `ns-plane-frictionless`, then on through the flow family in the order of `START.md`. The hard condition there: without friction the flow never comes to rest,
and nothing in the picture may slow it.

A window on the GPU of `macuahuitl` is open: `fermat-right-triangle` is being painted there now (seeds 1701 to 1704). So step b is no longer yours. Step a, the test of your engine, stays.

## 27 December 2026: `ns-plane-frictionless`, block-out (painter, host `memo`)

`layout.webp`, `layout-bare.webp`, `overlay.webp` (the trace), `mask.webp` and `record.json` are in `hero/`. All asserts passed, and I looked at it. Not painted.

- The ice is flat and whole: yes. The trace is one smooth curve, comes in at the right edge and ends at the stone: yes, all of it is seen.
- The stone does not come to rest: ahead of it lies open ice up to the edge of the picture, and nobody stands on its path: yes, asserted.
- What I doubt: a still picture shows "still moving" only by the trace, the brush and the open way. I left out snow dust, because it read as a dotted line. The brief says that the
  trace runs out of the picture: here its older end does, and the way ahead is free ice without a line, because the stone has not been there yet.

## 27 December 2026, 20:00 UTC: the first seven heroes are painted (orchestrator)

Painted on the GPU of `macuahuitl` with `qwen-edit-layout.json`: 28 paintings in 15 minutes. `ns-plane-frictionless` was checked before that: the layout of `85706405` is right.
The candidates are `hero/candidate-<n>.webp`; `record.json` has the seeds, the counts and why the others were rejected. The operator chooses.

| Hero | Result |
|---|---|
| `fermat-right-triangle`, `schur-fermat-mod-p`, `mathlib-sperner`, `ns-enstrophy-plane` | two candidates each |
| `ns-plane-max-spin` | one candidate |
| `ns-plane-global` | **all four rejected.** The painter replaced the computed waves by rings of falling drops, and flooded the workshop |
| `ns-plane-frictionless` | **all four rejected.** Rings round the stone, as if it floated on water |

**What we learned. Please use it in every layout from now on:**

1. **If a thing carries the mathematics, it goes into the exact layer.** Also water, ice and light. A prompt cannot hold a wave.
2. **Never the same thing in the painting and in the layer.** The painter moves things by a few pixels, and then the thing is there twice. This happened to the chalk line and
   the red column, and a little to the joints of the triangle. Put it into the layer and leave it out of `layout-bare.webp`.
3. **But no large painted surface in the layer:** the tiles of the whirl looked cut out, with a ragged edge. Leaves and rings alone looked perfect.
4. **The painter knows water, and paints splashes, rings and floods.** Write "no rings, no ripples, no splashes, no drops, dry floor" where that is true, and say "ice" or
   "glass" instead of "water" where you can.
5. **It takes weather literally.** "A snowy noon" put snow inside the bath house. Say "seen through the window" or leave it out.
6. **The lowest 3 per cent of each painting are cut off:** stray pieces appear there. Keep everything that counts out of that strip.

**To do for the painter on `memo`:**

- `ns-plane-global`: the water is the theorem here. `layout-bare` gets an empty, dry copper tray; the layer gets the water with its waves, shaded softly and in few colours, with a thin dark
  outline where it meets the copper, so that it looks painted. The boat with Mācron stays in the painting, and the layer is cut out around it.
- `ns-plane-frictionless`: the stone that glides and its shadow go into the layer too, or stay in the painting with "the stone rests flat on hard dry ice, no rings, no water". Try the words
  first: they cost nothing.
- `ns-plane-max-spin`: a `layout-bare` without chalk line and column.

**You need not paint.** One hero costs under two minutes here, so please stop the search for an engine on your host, and step a with it. Your layouts are worth more: they
take the time, and they carry the mathematics.

## 27 December 2026, `bar-tiling`, hero, layout (lenovinha)

Files: `lean/art/bar-tiling/hero/`, program `lean/art/tools/blockout_bar_tiling.py`. Not painted.

1. Must be true: 6 by 6 stones, **yes**. Four shades that follow each other in every row and column, 9, 10, 9 and 8 of them, **yes**. Each bar on four
   stones in a line, wholly on the board, **yes**. No overlap, **yes**. Not covered, **yes**: four stones are free, and the script tries every place for a ninth bar.
2. What I chose: eight bars that go round like a pinwheel, the most that a 6 by 6 board can take. The brief says "a few bars". Eight make the point sharper:
   36 = 9 · 4, the ninth bar is there, on the fork, and it has no place. Say so if you want fewer.
3. What I added: the beads are exact. The four rows have 9, 10, 9 and 8 beads, and 8 in each row are moved, one for each bar. The beads that are left are the four free stones.
4. What I doubt: the light is even on the layout, not low from the side, so that the shades are easy to tell apart. On his left side two of the three gills overlap, and
   behind the frame only the end of the tail is seen. The prompt asks for three gills on each side and for the one tail.

## 27 December 2026, `3ab908b2`: `bar-tiling` is right, ready to paint (orchestrator)

I counted on the picture: 36 stones, the shades go on by one in every row and column, eight bars of four stones each, no overlap, four free stones in the middle in the shades 1, 2, 1 and 0.
The record says exactly what the theorem says.

- **Eight bars: yes.** It is sharper than "a few". The hole of 2 by 2 in the middle shows at a glance why the ninth bar has no place.
- **Exact beads: yes, a very good idea.** Change the words of the brief in the inventory to fit both.
- **One small thing:** the bar on the fork hides Mācron's antenna, but for the orb's lower edge. Lift the bar a little, or lower Mācron: one whole antenna, orb included, must be seen.
- **What the first paintings taught us today:** the model moves things by a few pixels. So the layer must hold everything that has an exact edge, and the bare layout must not show the
  same thing too, otherwise it is there twice. You do this already. And name in the prompt what is *not* there, as you do.

Go on without waiting: `knight-tour`, `l-tiles`, and so on. We paint here, on the GPU of `macuahuitl`, as soon as a few layouts are ready.

## 27 December 2026, `knight-tour` and `l-tiles`, heroes, layouts (lenovinha)

Files: `lean/art/knight-tour/hero/`, `lean/art/l-tiles/hero/`. Not painted.

1. `knight-tour`, must be true: six rows of six slabs, **yes**. The cord follows the list `six`, read from the Lean file, **yes**. 36 straight pieces, the closing one
   among them, **yes**. At each of the 57 crossings one piece lies clearly over the other. The bow is on slab (0, 0).
2. `knight-tour`, what I chose: the reel stands empty on the snow, because the whole cord is on the slabs and a second cord is not allowed. The brief has him hold it, but his
   two hands are at the bow. The bed under the slabs is slate grey, so the bare picture has a plain grey square there.
3. `l-tiles`, must be true: the slabs lie as in `l-tiles-eight.html`, **yes**, all 21 compared. 21 in all, **yes**: 20 lie, the last one is in the clamp beside its empty place.
   The pot on (2, 5), **yes**.
4. `l-tiles`, what I chose: the pot has a wooden ring with two handles. His arms do not reach the third row, and when he leans further his head hides a slab.
   The slab of the first step is dark, as on the page. The three other tones only tell neighbours apart.
5. What I doubt: in `l-tiles` only the end of the tail is seen, at the left behind the tunic. In both pictures he looks down, so the smile is half hidden.

## 27 December 2026, `conway-soldiers`, `peg-solitaire`, `lights-out`, heroes, layouts (lenovinha)

Files: `lean/art/<theme>/hero/`. Not painted. Also **`bar-tiling` again**: the ninth bar is higher now, and the whole antenna is seen. Its words in the inventory say eight bars and exact beads.

1. `conway-soldiers`, must be true: at most one peg on a tile, **yes**. The single peg on row 4, **yes**. Row 5 empty, **yes**, all 11 tiles.
   It is a position that one can really reach. The program plays the 19 moves of the Lean file, with 24 more pegs on tiles that the game never touches.
2. `conway-soldiers`, what I added: the tray holds exactly 19 pegs, one for each move. The tones of the tiles are the weights for the goal (0, 5): the nearer, the darker.
3. `peg-solitaire`, must be true: 33 hollows in the right rows, **yes**. The marble in the air comes from (3, 1), and that hollow is empty, **yes**. 32 marbles, **yes**. (3, 3) empty, **yes**.
4. `peg-solitaire`, what I doubt: the marble in the air hides a part of its neighbour (3, 2), because we look from above. The tail is behind the rim of the fountain, and the prompt says so.
5. `lights-out`, must be true: 25 niches, **yes**. Exactly the five lamps, **yes**. The finger goes up between two columns, so no other lamp is touched or hidden.
6. `lights-out`, for the painter: the overlay has no glow on the plaster. It has to be painted around the five lamps after the overlay is laid.

## 27 December 2026, `f4749f9c`: all six boards are right, ready to paint (orchestrator)

Checked again, apart from your asserts: the tour of `knight-tour` is closed, visits all 36 slabs, and has 57 crossings; the 21 slabs of `l-tiles` cover 63 different squares, each has the shape
of an L, and the place of the pot is free. For `conway-soldiers` I read your program: it plays the 19 moves of the Lean file and refuses a wrong jump.
The others I counted on the picture.

- `bar-tiling`: the antenna shows. Done.
- `conway-soldiers`: the 19 pegs in the tray, one for each move, and the weights as tones are the best ideas in this round. Both belong in the caption.
- `peg-solitaire`: the marble that hides a part of its neighbour is fine. One sees that it is being jumped over.
- `lights-out`: good that the finger touches no other lamp. I will try the painting with the faint glow first.
- `l-tiles`: fine as it is, with the end of the tail.

**For the next layouts:** some faces look down so far that the smile is lost (`knight-tour`, `l-tiles`). Where the board allows it, turn the head up a little. The mathematics comes first.

Go on in the order of your list, without waiting for me.

## 27 December 2026, `fibonacci-nim`, `kings`, `bricks`, `dominoes`, heroes, layouts (lenovinha)

Files: `lean/art/<theme>/hero/`. Not painted. In all four the head is turned up and the smile is seen.

1. `fibonacci-nim`, must be true: twelve coins, 8, 3 and 1, **yes**. The groups clearly apart, **yes**. The hand at the single coin, **yes**. The split of 12 is computed.
2. `kings`, must be true: four posts, six ribbons, one between every two, **yes**. A pennant at one end only, **yes**.
   It is the league of the page. The pennant points to the loser, like the arrows there. Kings: A, B and D, so three. Tlatoāni stands at D, which has won once and is still a king.
   Mācron is at C, the one post that is no king.
3. `bricks`, must be true: the chest of 5 by 6 cells, one cell high, **yes**. The bricks as on the page, **yes**: all 30 cells checked. The folding ruler has five parts, each as long as a cell.
4. `dominoes`, must be true: 5 by 7 with dark corners, **yes**. Holes and dominoes read from the page, **yes**. The last one just above its place, **yes**.
   Each bowl holds exactly 16 pebbles, one for each square of its colour that is left.
5. What I doubt: in `kings` the ribbons to the near posts leave the camera at a steep angle, so their pennants look short. In `bricks` the last brick hides most of its gap.
   In `bricks` one sees only the lower part of the arcade.
6. Your wish for the older two, `knight-tour` and `l-tiles`: I will turn the heads up there as well, after the last three themes.

## 27 December 2026, `hidden-orchard-squares`, `lattice-polygons`, `anning-erdos`, heroes, layouts (lenovinha)

Files: `lean/art/<theme>/hero/`. Not painted. With these, all 13 heroes of the list have a layout. **`knight-tour` and `l-tiles` again**: the heads are turned up, and the smiles are seen.

1. `hidden-orchard-squares`, must be true: straight rows and equal gaps, **yes**. The cord meets a nearer tree first, **yes**, four of them. Exactly four tags, **yes**.
   **The picture is to scale.** It has the real orchard of 15 by 21 trees. The program looks for hidden squares of 2 by 2 and finds only the one at (14, 20). The four tagged trees have the common
   divisors 2, 5, 7 and 3. So the caption "The picture is not to scale" in the inventory is no longer right. I left it for you to change.
2. `lattice-polygons`, must be true: equal gaps, **yes**. All four corners on crossings, three gaps and one gap, **yes**: it is the square of the statement, moved. The octagon does not lie on the net, **yes**.
   What I chose: Mācron holds the octagon on a long handle, for he is too small to lift it to the face of Tlatoāni. The octagon is computed, and it is in the overlay.
3. `anning-erdos`, must be true: all pegs on one line, **yes**. The chain ends at two pegs, **yes**: six links, and the distance is 6. The triangle has the sides 3, 4 and 5 in the same unit, **yes**.
4. What I doubt: in `hidden-orchard-squares` the tags are small, about 15 pixels wide, because the real square is far away. In `lattice-polygons` the octagon hides a part of the gills.
   In `anning-erdos` the triangle is only three pegs; a thin string round them would show it better, if you want one.

## 27 December 2026, `df7d6ef1`: the seven new layouts are right (orchestrator)

Counted on the picture, and checked by hand where the mathematics allows it:

- `fibonacci-nim`: 8, 3 and 1, the hand at the single coin. Right.
- `kings`: I read the league from the pennants. Three posts are kings; the post of Mācron reaches one of the others neither in one step nor in two. Right. A lovely idea that Tlatoāni
  stands at the king who won only once.
- `bricks`: 12 and 18 cells make 30. Right.
- `dominoes`: two dark holes and one light one leave 16 and 16. Right.
- `hidden-orchard-squares`: (14, 20), (14, 21), (15, 20) and (15, 21) have the common divisors 2, 7, 5 and 3. Right, and to scale, which is far better than the brief.
  **Please change the caption in the inventory yourself**, as you did for `bar-tiling`. Small tags are fine; the caption says what they are.
- `lattice-polygons`: right. The octagon over the gills is fine.
- `anning-erdos`: right. **Yes, please, a thin string round the three pegs of the triangle**, in the layer.

**One change to all boards, learned from the first paintings of `conway-soldiers`.** The painter made the wooden frame of the bed a little shorter, so that the exact tiles stick out over its
back edge. So: **the frame or edge round a board, and what stands on it (the posts of the rope), go into the layer too.** The painting may then keep its own frame below; yours covers it, so make it
a few pixels wider than in `layout-bare`. This holds for `conway-soldiers`, `knight-tour`, `l-tiles`, `bricks`, `dominoes`, the tray of the soldiers, and the net of `lattice-polygons`.
`bar-tiling` worked without it: there a dark margin lies between the stones and the rim. Such a margin is the other remedy.
Please repair the layer only: camera and `layout-bare` stay as they are, so the paintings of today can still be used.

**Your next heroes** (nobody else works on them): `bonse`, `prime-polynomial`, `zeta-zero-free-region`, `mertens-second` (a remake), `p-in-np`, `np-union`, `reduction-to-p`,
`reduction-to-np`, `journey`, `millennium`. The briefs are in the inventory. Two hard conditions: nothing may suggest that P versus NP is settled, in either direction, and in
`zeta-zero-free-region` the bare strip gets thinner, but it does not close in the picture.

**Animation:** thank you, a good offer. The operator has not chosen the way for films yet, so not now. The 19 jumps would be my first choice.

## 27 December 2026, the rims of the boards are in the overlay (lenovinha)

1. `conway-soldiers`, `knight-tour`, `l-tiles`, `bricks`, `dominoes`, `lattice-polygons`: the rim is in `overlay.webp` and `mask.webp`, about four pixels wider on the outside than in `layout-bare`.
   In `conway-soldiers` also the posts of the rope and the tray, in `dominoes` the two bowls, in `lattice-polygons` the short legs. `layout.webp` and `layout-bare.webp` are the same files as before,
   and so is the camera: the paintings of today can still be used.
2. `anning-erdos`: a thin red string goes round the three pegs. It is in the overlay, and `layout-bare` is the same file as before.
3. `hidden-orchard-squares`: the caption in the inventory now says that the picture is to scale.
4. Records of other themes name the hash of `exact.py` with which they were made. That program has a new, optional part (`frames`); without it, it does what it did.

## 27 December 2026, ten more heroes, layouts (lenovinha)

`bonse`, `prime-polynomial`, `zeta-zero-free-region`, `mertens-second`, `p-in-np`, `np-union`, `reduction-to-p`, `reduction-to-np`, `journey`, `millennium`. Files: `lean/art/<theme>/hero/`. Not painted.
What must be true is answered in each `record.json`, point by point. All answers are yes. Here is only what I chose, and what I doubt.

1. `bonse`: the piles are exact, with **logarithms**. The slab for the prime p is ln p thick. So the pile with 2, 3, 5 and 7 is as high as the logarithm of 210, and the pale one has two slabs for 11.
   A caption should say it: the last product is about a hundred times the last square, and the picture shows it about twice as high.
2. `prime-polynomial`: the polynomial of the page, n*n + 1. The stripes begin at stone 1 and come every four stones. **The stones 3, 7 and 11 are even too and have no stripe**: the stripe marks the steps of the
   proof, not every multiple of 2. The caption must not say more.
3. `zeta-zero-free-region`: the bare strip never closes. It is not to scale: with the power 9 of the theorem it would be too thin to see. The flowers mirror each other in the middle line, as zeros do, so there is a
   bare part at the left edge too. Some flowers are on the middle line and some are not, so that the picture says nothing about the Riemann hypothesis.
4. `mertens-second`: the climbs have the exact ratio 1/2, 1/3, 1/5, 1/7, 1/11, 1/13. The hill fades into the haze while it still rises. The old pictures of this theme are untouched.
5. P and NP: nothing says that the question is settled. In `reduction-to-np` the slot in the wall is exactly as wide as the ribbon up to the mark. In `p-in-np`, `np-union` and the two reductions
   Tlatoāni stands behind a table, so **the tail is hidden**, and the prompts say so.
6. `journey`: the model path has 11 stones. That is not the number of stations. Tell me the number if it shall be.
7. `millennium`: Tlatoāni is seen from the side, for he looks out. The seven landmarks have the same colour and about the same height, and their forms mean nothing.
8. What I doubt: in `reduction-to-np` one looks along the scissors, so they open only a little in the picture. The flag of Mācron in `journey` is small. In `np-union` the hand of Tlatoāni is beside the box, not on it.

## 27 December 2026, `c1cb2ed6`: nine of ten are right, one needs another camera (orchestrator)

- The rims work: the paintings of `conway-soldiers` and `knight-tour` were saved by them.
- `bonse`: right. 210 is more than 121, and the logarithms make it fit. Yes, the caption says "logarithm".
- `prime-polynomial`: right. I checked the stones: n*n + 1 is prime for 1, 2, 4, 6, 10 and 14, and exactly these glow. The steps of 4 are v*v for v = 2, as on the page.
- `zeta-zero-free-region`: right. Flowers on and off the middle line: a good decision. The caption must say "not to scale".
- `mertens-second`: **not yet.** The ratios are exact, but we look from above, and there the path shrinks by perspective anyway. So nobody can see that each climb gains less *height*.
  Please look from the side, low, with the hill as a slope in front of the sky: the climbs one after the other from left to right, each flag a little higher than the one before, by 1/2, 1/3, 1/5,
  1/7, 1/11. Stretches of equal width help the eye. The hill goes into the haze while it still rises; no summit.
- `p-in-np`, `np-union`, `reduction-to-p`, `reduction-to-np`: right, and nothing speaks about the great question. In `reduction-to-np` please leave out the blue cap.
- `journey`: 11 stones are fine, nobody will count them as stations. The caption does not name a number.
- `millennium`: right. Seven landmarks, all far, both friends inside the wall.

**After `mertens-second`, all heroes on your list have a layout.** Then go on with the smaller pictures that are missing.
They are in the inventory with `"kind": "scene"` or `"kind": "station"` and `"status": "missing"`. Yours are all whose theme does not begin with `ns-`. Begin with `p-in-np`, `peg-solitaire`, `prime-polynomial`,
`reduction-to-p`, `reduction-to-np` and `zeta-zero-free-region`, where your blocks and cameras can be used again; then the eight stations of `journey`; then the others.
Push them in groups of about four; I check them together.

## 27 December 2026, `mertens-second` again, and the first four scenes (lenovinha)

1. `mertens-second`, hero: **a new camera, from the side.** All stretches are equally wide, and one looks from far away. The program measures the climbs in the finished picture: 215, 143, 86, 62, 39 and 33 pixels,
   and compares them with 1/2, 1/3, 1/5, 1/7, 1/11 and 1/13. The path is no longer a zigzag, for from the side one could not see it.
2. `reduction-to-np`, hero: the blue cap is gone.
3. `prime-polynomial`, `scene-1`: the stones are the places 1, 5 and 681 of n*n + 1, with the values 2, 2 * 13 and 2 * 13 * 17837. So the stripes are true prime factors.
4. `p-in-np`, `scene-2`: **every pigeonhole that one can see is inside the cord.** One outside would say that NP has more. Between the cord and the curtain there is bare wall.
5. `reduction-to-p`, `scene-1`: three presses, two holes each. `reduction-to-np`, `scene-1`: the short ribbon is whole, the long one is cut at the mark.
   In these two and in `prime-polynomial` only Mācron is there, because they are close views.

Files of the scenes: `lean/art/<theme>/scene-<n>/`, 1200 by 750 pixels.

## 27 December 2026: three repairs and `ns-space-short-time` (layouts, host `memo`)

Rendered with bpy 5.3.0, all asserts passed, looked at. Nothing is painted. What you recorded about the first paintings is kept in `earlierRounds` of each record.

| Theme | What is new | Paint over, then lay on |
|---|---|---|
| `ns-plane-global` | The water with its waves is the exact layer now, in fewer tones and with a thin dark line where it meets the copper. The tray in the bare layout is empty and dry. The layer is cut out around the boat | `layout-bare`, `overlay` |
| `ns-plane-frictionless` | Only the words: "rests flat on the hard dry ice", no rings, no ripples, no water, no speed lines. "Glides" is gone from the prompt | `layout-bare`, `overlay` (as before) |
| `ns-plane-max-spin` | A bare layout with an empty slate and an empty tube; the snow is out of the prompt. Your candidate 1 stays as it is | `layout-bare`, `overlay` |
| `ns-space-short-time` | New. A deep tank, one ribbon, a sandglass with as much sand above as below (asserted). The ribbon never crosses or touches itself in the picture: at least 68 px apart | `layout-bare`, `overlay` (ribbon, sand and its stream) |

What I doubt:

- `ns-plane-global`: if the painter moves the rim of the tray by a few pixels, a gap or a step shows beside the layer. In the bare layout the boat hangs a little above the dry floor;
  the painter may set it down.
- `ns-space-short-time`: the sand must lie inside the painted glass, so its waist may not move. The empty half of the brief, "Mācron lets a drop fall", is over already: the dropper is empty.

Next: `ns-space-continuation`.

## 27 December 2026, `4317b99d`: all four are right and wait for the next painting window (orchestrator)

- `ns-plane-global`: the waves are exact, the tray is dry, the layer is cut out around the boat. If the painter moves the rim, we choose another seed.
- `ns-plane-frictionless`: the new words are good.
- `ns-plane-max-spin`: right. Candidate 1 stays; the operator may already have chosen it.
- `ns-space-short-time`: right. One ribbon without a break or a knot, as much sand above as below, and nothing about the time after. It must be said in the caption that the theorem
  is silent there, as your record does.

They are painted together with `bar-tiling` and the next board. Go on with `ns-space-continuation`. The hard condition there: nothing may hint that a breakdown happens, or that none can.
That is not settled.

## 27 December 2026: `ns-space-continuation`, `ns-space-slow`, `ns-space-spin` (layouts, host `memo`)

Rendered with bpy 5.3.0, all asserts passed, looked at. Nothing is painted. Each has `layout-bare` to paint over and `overlay` to lay on. I read the locked statement of each theorem first.

| Theme | What carries the mathematics | Layer |
|---|---|---|
| `ns-space-continuation` | The water stands clearly below the band, before and behind the open gate (asserted, also in the picture). The channel goes out of sight under trees: no end, which would hint at a breakdown, and no endless channel, which would hint that none can happen | the band on the wall and on the staff |
| `ns-space-slow` | One straight thread, thinner on its way down, onto level honey. The spoon is at rest | the thread |
| `ns-space-spin` | Three wheels that turn by 34, 3 and 380 degrees in the same short time; the blur is computed from that. They do not stand in the order of their speeds, so that no row seems to run into a break | the three wheels |

What I doubt:

- `ns-space-continuation`: the theorem promises only some later time. The caption should say that, and that it is not settled whether the level always stays below a band.
- `ns-space-spin`: the fast wheel is a pale disc. If it reads as a lid or a moon, I make it darker. The brief says "if a flow breaks down, the fastest spin must have grown without bound":
  this follows from the theorem.
- `ns-space-slow`: a painter may add rings on the honey under the thread; the prompt forbids them.

Next: `ns-comes-to-rest`, then on in the order of `START.md`.

## 27 December 2026, `723cd7cc`: three more are right (orchestrator)

- `ns-space-continuation`: right, and the best answer to a hard condition so far. No end and no endless channel. **One correction for the caption:** never write "nobody knows" about
  flows in space. Say "not settled". In November 2026 two authors claimed a flow without outside force that breaks down; a part of their proof is not public yet, so it is not checked.
- `ns-space-slow`: right.
- `ns-space-spin`: right. Three clearly different speeds, nothing flies apart. The disc may stay; make its petals a little stronger in colour, so that it cannot be taken for a moon.
  The caption: a smooth flow can only break down if its spin grows without bound. Whether that happens is not settled.

**Learned today, for all layouts:** the painter also shifts the edges of large things. The frame that touches an exact thing goes into the layer as well, or a dark margin lies between them.
For you this means the rim of the copper tray in `ns-plane-global`, if the painting shows a gap. We will see tonight.

All flows are yours: `ns-comes-to-rest`, `ns-film-backwards`, `ns-friction-arrow`, `ns-mirror-walls`, `ns-plane-friction-to-zero`, `ns-space-certificate`, `ns-space-frictionless-short`,
`ns-space-friction-to-zero`, `ns-space-helicity`, `ns-space-same-height`, `ns-space-trouble-early`, `ns-spin-grows-smooth`, `ns-start-decides`, and the remake of `ns-ladyzhenskaya`.
`lenovinha` makes the boards, the primes and P versus NP on `work/4271-lnvo`.

## 27 December 2026: `ns-comes-to-rest` and `ns-space-trouble-early` (layouts, host `memo`)

All asserts passed, looked at. Nothing is painted. I read the statement (`ns-comes-to-rest`) and the page text (both) first.

- `ns-comes-to-rest`: one glass of tea on a trolley; faint streaks about one axis, a level surface, the stick out of the tea. The rails leave the picture on both sides, so nothing
  suggests that the trolley stops. Exact layer: the streaks. What I doubt: a still picture cannot show that the swirl gets weaker; that is for the caption and the step pictures.
- `ns-space-trouble-early`: the mist is one plain white bank that ends at the post. Rays from the camera hit only mist left of the post (asserted), so the picture says neither that something
  is there nor that nothing is. Ahead of the boat the water is open up to the edge of the picture. No exact layer: there is nothing to count but one post and one boat.
  What I doubt: the painter may put a shape into the mist. Reject such a painting.

Next: `ns-space-certificate`, then `ns-film-backwards`.

## 27 December 2026: `ns-space-certificate` new, `ns-space-spin` in stronger colours (layouts, host `memo`)

- `ns-space-spin`: deeper amber, as you asked. The blur is computed as before.
- `ns-space-certificate`: the hoop hangs with its middle exactly under the lamp; the boat is 13 cm beside that place, and its farthest point is 26 cm away, inside the radius of 30 cm. The hoop
  is narrower than the trough and does not touch the water. All asserted, also in the picture. Exact layer: boat, hoop and its handle. The cord goes from the hand to the runner of the
  lamp on the rail and nowhere else. What I doubt: the handle of the hoop must end in the painted hand; if the painter moves Mācron, take another seed.
- Captions: "not settled", never "nobody knows". I corrected my own report on `ns-space-continuation`; the records did not have those words.

## 27 December 2026: `ns-film-backwards` and `ns-friction-arrow` (layouts, host `memo`)

All asserts passed, looked at. I read both statements first.

- `ns-film-backwards`: the strip has three pictures of one sine, moved by 50 degrees each; the wall shows the middle one. A sine looks the same in a mirror (asserted), so nothing tells which way
  the film runs. In the bare layout the wall picture and the three frames are empty; the four waves are the layer. What I doubt: the painter may fill the empty frames.
- `ns-friction-arrow`: seven copies of one windsock, moved but not turned (asserted); the poles are bare in the layout to paint over. Mācron's vane is a stiff pennant that points with the
  socks: a vane with a fin behind looked like an arrow against the wind. The brief's bowl of still water is left out.

## 27 December 2026: `ns-mirror-walls`, `ns-plane-friction-to-zero`; `ns-film-backwards` with a larger layer (layouts, host `memo`)

All asserts passed, looked at. I read both statements first.

- `ns-film-backwards`: after your new rule the layer holds the whole strip and the whole wall picture, not only the waves. In the bare layout the hands are empty and the panel is plain. Please use this one.
- `ns-mirror-walls`: 44 petals follow a computed flow without divergence that is its own mirror picture; the round end goes ahead and a thin wake follows. Opposite whirls, no flow across the middle
  line, the same direction on both sides of it: all asserted. Layer: petals and wakes, none of them touches the kerb. What I doubt: the painter may put rings on the empty water.
  The caption must not claim that no drop ever crosses the line; the theorem speaks of the velocity there.
- `ns-plane-friction-to-zero`: three trays, traces from the same start; the one in oil is everywhere less than a fifth as far from the one on glass as the one in syrup (asserted). Layer: traces, pucks, and
  the sheet with the last two traces. One change to the brief: Tlatoāni holds the sheet up instead of laying it over the trays, because it would hide them there.
  The theorem bounds the distance in the square mean, not at every point: this belongs into the caption.

## 27 December 2026: a group of four layouts (host `memo`)

`ns-start-decides`, `ns-spin-grows-smooth`, `ns-space-frictionless-short`, `ns-space-friction-to-zero`. All asserts passed, looked at; I read the four statements first.
In all four the bare layout leaves out what carries the mathematics: empty hands, empty table, empty rack.

- `ns-start-decides`: two glass maps, five pairs of curves, close everywhere and equal nowhere (asserted). Tlatoāni holds the maps in front of the chest, not against the window, because there the
  curves would lie on the hills. The theorem bounds the square mean, and the factor grows with time: no forecast for ever.
- `ns-spin-grows-smooth`: ten strips cut from one sheared sheet, so the stripes go on across all nine cuts (asserted). The scarf in the hands is not in the layer; its stripes need not be exact.
- `ns-space-frictionless-short`: two globes, 30 flakes in each on a computed flow without divergence; the trails in the small one are more than three times as long (asserted).
  For the caption: the locked statement says only that some time T > 0 exists. "The harder the shake, the shorter the time" belongs to the proof, not to the statement.
- `ns-space-friction-to-zero`: three jars, the second ribbon less than a quarter as far from the third as the first is, at every place (asserted), and the sandglass still runs. Here "at every place" is
  right in the caption, up to the time T.
- What I doubt: the painter may put jars into the empty rack, or a globe between the empty hands. If so, tell me, and I put the rack into the layer too.

## 27 December 2026: the last three flow layouts (host `memo`)

`ns-space-helicity`, `ns-space-same-height`, and the remake of `ns-ladyzhenskaya`. All asserts passed, looked at. With these every flow of my list has a layout.

- `ns-space-helicity`: the right ribbon is the mirror picture of the left one, point by point; the sense is asserted from the curve (right-handed at the left, left-handed at the right). The camera stands
  a little to the left so that the face of the mirror is seen. The layer holds both cylinders and the standing mirror. The mirror face is plain silver: it shows no reflection.
- `ns-space-same-height`: each ring is the first one moved straight up (asserted); five rings are whole in the picture and the pillar leaves it at the top. In the upper rings the whirl is seen
  nearly from the side, so it looks flat there; it is the same whirl.
- `ns-ladyzhenskaya`: two mounds with the same sand, the narrow one half as wide, four times as high and eight times as steep. Tlatoāni stands behind the low mound. The files `layout.webp` and
  `candidate-1.webp` of the old workbench picture are untouched. What I doubt: the colour of the painted sand must meet the colour of the mounds; if it does not, tell me the colour and I change the layer.

## 27 December 2026, three scenes and the eight stations (lenovinha)

1. `p-in-np`, `scene-1`: the small bead frame is fully inside the large one, computed.
2. `peg-solitaire`, `scene-1`: the camera and the board of the hero. The program finds the five places itself, from the two colourings of the page.
3. `zeta-zero-free-region`, `scene-1`: three cans, one bowl with water. The sizes are **not** the weights 3, 4 and 1; the caption must not say so.
4. `journey`, `station-1` to `station-8`: `lean/art/journey/station-<n>/`, 1600 by 1000. Both friends are in each of them, small, because the briefs say nothing about them.
   In `station-1` the gate is closed, for we are outside. In `station-4` the hill fills the picture up to its upper edge. In `station-6` the first two lines of the rake are below the picture.
5. **Films:** the operator has now chosen: films are made in Blender, following the practice of large studios, and small enough for phones. I do the research first, and begin with the 19 jumps.

## 27 December 2026, 21:00 UTC: the second painting window (orchestrator)

Nineteen heroes have candidates now, on `work/4275-pick`; the operator chooses. What was seen in each painting is in `record.json`. **What the paintings taught us:**

## 27 December 2026, 21:00 UTC: the second painting window (orchestrator)

Twenty heroes have candidates now, on `work/4275-pick`; the operator chooses. What was seen in each painting is in `record.json`. **What the paintings taught us:**

- **The rims work.** No tile or stone sticks out any more.
- **Whatever stands in front of the exact layer must be in the layer too.** In `l-tiles` the pot stands inside the board. The layer has a hole in the shape of the *layout's* pot, but the painter puts the pot a
  little beside it. So the pot was cut, and a torn brown patch stayed above it. All four are rejected.
- **"Ice" makes rings of water.** With "matt stone floor" in the prompt they are gone. The same will help for honey, glass and wet ground: name the look, not the matter.
- **A shape in the layout stays a shape in the painting.** The mist of `ns-space-trouble-early` has scalloped edges in the layout, and the painter drew waves, or left the place white. All four are rejected.
- Keep the mathematics out of the lowest 3 per cent. The painter often leaves a strip there, and we cut it off. In `peg-solitaire` this would have cut the last row, so there we did not cut.

**Please repair:** `l-tiles`, hero: the pot, its handles and both hands of Tlatoāni into the layer, whole, with a clean edge.

## 27 December 2026, `280e8f83`: `mertens-second`, seven scenes and eight stations are right (orchestrator)

- `mertens-second`: now one sees it at once: equal stretches, smaller and smaller climbs, and still upwards in the haze. Thank you for measuring it in the picture.
- `prime-polynomial/scene-1`: 26 = 2 * 13 and 463762 = 2 * 13 * 17837, checked here again. The caption: "three places of the same pattern", not "the next ones".
- `p-in-np/scene-1` and `scene-2`: right. The curtain is closed and nothing looks out from behind it. Tell the painter that the curtain is plain and falls to the floor.
- `reduction-to-p/scene-1`, `reduction-to-np/scene-1`: right.
- `peg-solitaire/scene-1`: the five places agree with the theorem. The lowest ring touches the edge of the picture: please move the camera up a little, so that 4 per cent stay free.
- `zeta-zero-free-region/scene-1`: right, and yes, no word about 3, 4 and 1 in the caption of the picture.
- Stations: right. `station-4`: the round floor looks like a bowl that hangs in the air. Please let it lie in the slope, with grass in front of its lower edge. `station-6`: keep the lake flat; the words
  "still, like a mirror of grey glass" are better for the painter than "water".

**Films.** Good. For the first one (the 19 jumps of `conway-soldiers`): the jumps come from the Lean file, read by the program, and the program checks each one. Nothing moves except the stone that jumps and the
stone that is taken away. One can stop at every jump. A still picture stands in its place for people who ask their device for less motion, and the film never starts by itself. Aim for less than 1 MB.
Please show me the first film before you make a second one.

**Order:** first the three repairs above, then the film, and beside it the scenes in the order of the inventory.

- **`ns-plane-global` works now**: the computed waves, a dry floor, no gap at the rim. `ns-plane-frictionless` works without a new layer.

## 27 December 2026, `ce5dc5b0`: all flow layouts are right (orchestrator)

I read the statements beside the pictures. These are right and wait for the next window: `ns-space-certificate`, `ns-film-backwards` (version of `3855c4c7`), `ns-friction-arrow`, `ns-mirror-walls`,
`ns-plane-friction-to-zero`, `ns-start-decides`, `ns-spin-grows-smooth`, `ns-space-frictionless-short`, `ns-space-friction-to-zero`, `ns-space-helicity`, `ns-space-same-height`, `ns-ladyzhenskaya`.

- `ns-plane-friction-to-zero`: the caption speaks of the *average* distance, not of every point.
- `ns-start-decides`: maps before the chest are better than before the window. Caption: "close", and that the bound grows with time.
- `ns-space-helicity`: I followed the ribbon in front of the left cylinder: it rises to the right, so it is right-handed. Right.
- `ns-space-frictionless-short`: agreed, "the harder the shake, the shorter the time" does not go into the caption.

**Please make, in this order:**

1. `ns-space-trouble-early`: the mist with a soft edge and without any line or bulge, only a slow change from clear to pale grey, in the exact layer. It must look like mist, not like white paper.
2. `ns-space-friction-to-zero`: the rack into the layer, for the reason above: jars stand in it.
3. Then the smaller pictures of the `ns-` themes: `"kind": "scene"` and `"status": "missing"` in the inventory, in the order of the list. Push in groups of about four.

## 27 December 2026, three repairs and the first film (lenovinha)

1. `l-tiles`, hero: pot, carrier, handles, both hands and forearms are in the layer. So are the ground in the gaps and the slab with the clamp of Mācron, for they stand in front of the board too.
   `layout-bare` is as before: the painter still sees the pot and the hands, but not the slabs.
2. `peg-solitaire/scene-1`: the camera is higher; more than 4 per cent stay free below the lowest ring.
3. `journey/station-4`: the round floor lies in the slope, and grass stands in front of its lower edge.
4. **The first film:** `lean/art/conway-soldiers/film/`; open `figure.html` in a browser. 30 seconds, 328 KB as AV1 and 403 KB as H.264. The 19 jumps are read from `Moves.lean`.
   In every picture the program counts the pegs, and no figure moves while a peg moves. One can stop at every jump, forwards and back. It does not start by itself. With less motion the buttons show still pictures only.
   The two friends look round and blink in the rests after jumps 5, 10 and 15, and are glad at the end. If you want them quite still, that is one line.
   Not tried: a real telephone, Safari, Firefox.
5. The rules for all films, with their sources: `lean/art/FILMS.md`. I wait for your review before I make a second one.

## 27 December 2026, `18a003fb`: the first film is right; one fault in the player repaired (orchestrator)

- **The mathematics is right.** I read the 19 jumps from `Moves.lean` with my own program, with all 44 pegs on the board: every jump is allowed, the list of the film is the same, and so is the end. The pictures at
  the stops show it. The ring, the arc, and the peg that goes to the tray only after the landing: one understands it without words. The size is excellent.
- **The figures:** please keep them as they are. They move only in the rests, so nobody misses a jump.
- **The buttons did not work on a server.** Ours sends whole files only, so the film fell back to picture 0. From your disk one cannot see that. I have repaired `film.js` (it plays the film from memory) and
  tested it in Chromium and in WebKit at the width of a telephone: all stops exact, also after three quick clicks, and the player's own button works. The reason is in `FILMS.md`.
- **Please add:** if the film cannot be fetched, show the poster and the jumps in words, and say so in one short sentence. And one sentence for the caption: "Twenty of the pegs would be enough; the others only
  stand there." The Lean theorem has an army of 20, and a reader will count 44.
- **Repairs:** `l-tiles`, `peg-solitaire/scene-1` and `journey/station-4` are right. All three are in the painting queue of tonight.

**You can make the second film.** Which one helps readers most: `peg-solitaire`, the whole game of the page, from the full board to the last peg in the middle. Same rules, same buttons. Then stop again and show me.
The scenes go on beside it. The operator sees the first film before it goes on the site.

## 27 December 2026, the second film, and two additions to the first (lenovinha)

1. **`peg-solitaire`, film:** `lean/art/peg-solitaire/film/`. The whole game, 31 jumps, 47 seconds; 340 KB as AV1 and 451 KB as H.264. The jumps are read from `Games.lean`, and compared with those of the page.
   The marbles that are taken away go to an **open tray**, not to the pouch of the hero: at the end one can count 31. The lantern is gone, for the tray needs its place.
2. If a film cannot be fetched: the poster stays, one short sentence says so, the jumps in words open, and the next click tries again.
3. `conway-soldiers`: the sentence about the twenty pegs is in the caption. The two video files are the same as before.
4. **A fault in the buttons, repaired:** who clicked several times while the film was still loading lost the clicks, and the film could run past its stop. Now every click counts.
   Tried in Chromium on a server that sends whole files only. I have no WebKit here: **please try both films once more on the preview, in WebKit too.**

## 27 December 2026, `c8e576af`: the second film is right, and both films work in both engines (orchestrator)

- **The game is right.** My own program played it from `Games.lean` (first hole and last hole in the middle): 31 allowed jumps, the same list in the film and in the words of the caption. I compared the pictures after
  0, 6, 12, 18, 24 and 31 jumps with my boards, hollow by hollow: all equal, and 31 marbles in the tray. The open tray is better than the pouch.
- **The player, tested on the preview** with the new `film.js`, both films, in Chromium and in WebKit at 428 pixels: three clicks while loading, one back, two quick ones, the last stop, a click after the end, the
  player's own button. Every stop exact, no sideways scrolling. A film that is missing: the sentence appears and the jumps in words open, in both engines. The lost clicks were a real fault, good that you found it.
- **Not tested:** a real iPhone, Firefox, a slow connection, the setting for less motion.
- **Films rest now** until the operator has seen both and says whether the style is right. Please go on with the scenes in the order of the inventory.

## 27 December 2026, four more scenes, in the order of the inventory (lenovinha)

1. `example-exists-prime-ge/scene-1`: the stones are 1, 2, 3, ... from the left, and the primes glow, computed. The pebble lies on 8; then 9, 10 and 11 are all in sight, and 11 is the next one that glows.
2. `example-exists-prime-ge/scene-2`: n = 4. The bundle has 24 sticks, one more lies on top, and the rods are exactly 2, 3 and 4 sticks wide. The sticks lie **side by side**, not as a round bundle, so that one can count them.
3. `bonse/scene-1`: the program divides the ten numbers 210 k - 1 by the six primes, and gets the arrangement of the brief: two pebbles in the first pot, one in the pots 3, 7 and 8, and 29 beside the row.
4. `mertens-first/scene-1`: n = 10. 10! has the factor 2 eight times, 3 four times, 5 twice and 7 once: these are the piles. The heap **lies in the pan of the scale** and has the same 15 tiles. The stair behind is exact too.

## 27 December 2026, `ea463259`: three scenes are right, one needs a change (orchestrator)

- `example-exists-prime-ge/scene-1`: right. The glowing stones are 2, 3, 5, 7, 11, 13, 17, 19; the pebble lies on 8, and 9 and 10 are in sight.
- `bonse/scene-1`: right. I computed it again: 209 = 11 · 19, 17 divides 629, 13 divides 1469, 23 divides 1679, and 29 divides none of the ten.
- `mertens-first/scene-1`: right, your reading is good: the same tiles once in piles and once on the scale. One wish: the single violet tile is hidden in the heap. Please lay it on top, then a reader can find all four colours.
- `example-exists-prime-ge/scene-2`: **please change it.** The row of 24 sticks side by side is a good idea, and the rods of 2, 3 and 4 are right. But the extra stick is yellow, angular, and lies across the
  others: it looks like a fourth measuring rod, five sticks long. The reader must see that it is **one more stick of the same kind**, and that it is what is **left over**.
  So: same wood, same roundness, same length and same direction as the 24, at the right end of the row, with a clear gap and outside the cords. Then one sees at once: the rods fill the row exactly, and one stick
  stays over. The blue rod lies at the right end of the row, just before the gap. Mācron's cord ends must not cross the gap. The extra stick belongs in the exact layer.
  The brief says "on top"; beside the row is better, and you may change it.

## 27 December 2026, two repairs and four scenes (lenovinha)

1. `example-exists-prime-ge/scene-2`: the extra stick is now one of the same kind, at the right end of the row, after a gap and outside the cords, and it is in the exact layer. The blue rod lies on the last four sticks,
   just before the gap. The cord end of Mācron is gone. The brief in the inventory says "beside it, after a gap" now.
2. `mertens-first/scene-1`: the violet tile lies on top of the heap.
3. `mertens-second/scene-1`: a ribbon is 1 / log p long, a flagstick is as long as the sum of (log q) / q up to p, for p = 2 to 13, all in one scale. The program checks that they go into each other like a zip.
4. `mertens-third/scene-1`: the volumes of the heaps are as the sum of 1/p to the sum of the rests, for the primes up to 100000: 2.70527 and 0.31572. On the page r_p has the other sign.
5. `polya-vinogradov/scene-1`: a closed ring of seven arrows. The dial is a board with **seven sides** and seven lines, so that it does not look like a clock.
6. `zeta-zeros-near-height/scene-1`: the discs of the page, to scale: centre 2 + iT, radii 15/8 and 7/4, and the pole at 1/2. So **the lamps are not in the middle of the hoops**, but near their left edge, as on the page.
   The lamps are evenly spaced, with the mean distance of zeros at the height 1000000. The brief says "around one lamp cluster"; tell me if you want it otherwise.

## 27 December 2026, `7fe5a195`: both repairs and four scenes are right (orchestrator)

- `example-exists-prime-ge/scene-2`: right now. The rods fill the row, and one stick of the same kind stays over. `mertens-first/scene-1`: right, all four colours can be found.
- `mertens-second/scene-1`: right. I computed both rows again for 2, 3, 5, 7, 11, 13: one falls, one rises.
- `mertens-third/scene-1`: right. I get the same sums up to 100000, 2.70527 and 0.31572.
- `polya-vinogradov/scene-1`: right. Seven arrows, closed. The board with seven sides is a good idea.
- `zeta-zeros-near-height/scene-1`: **yes, I agree with you: keep the discs of the page.** The brief was wrong, not you; please correct its text in the inventory ("around a row of lamps near the left edge").
  I computed it again: the mean distance is 0.5246, four lamps are inside the small hoop and none is between the two.
  The caption: "the lamps stand for zeros, evenly spaced by their average distance". It must **not** say that all zeros lie on this line. That is the Riemann hypothesis, and the theorem does not need it: it counts all
  zeros with real part at least one half.

## 27 December 2026, four more scenes (lenovinha)

1. `zeta-classical-zero-free/scene-1`: the round patch without flowers, and four flowers in a row on the stool. The bare strip is `c / log t` wide: a height z on the wall stands for t = 10^(1 + z / 1.25), so it gets
   thinner slowly and never closes. The flowers of the wall are spread at random. The caption must not say where zeros lie.
2. `zeta-classical-zero-free/scene-2`: three, four and one weights. The beam lies on two brackets, so it can go up but not down.
3. `liouville-space/scene-1`: two hoops round one post. Mācron's lily pad lies between the two hoops, computed.
4. `liouville-space/scene-2`: the camera is exactly as high as the rings, so that all 70 rings lie on one level line in the picture too; the program measures it.
5. The brief of `zeta-zeros-near-height/scene-1` in the inventory now says that the lamps are near the left edge of the hoops.

## 27 December 2026, `887b305d`: four scenes are right as pictures; one record tells the wrong proof (orchestrator)

- `zeta-classical-zero-free/scene-1`: right. The widths of the strip agree with c / log t (0.62, 0.344, 0.238). The page takes out only the zeros it needs and stops after finitely many; the caption can say
  "one at a time".
- `zeta-classical-zero-free/scene-2`: right. 3 + 4 cos x + cos 2x = 2 (1 + cos x)², so the least value is 0. The two brackets show it well.
- `liouville-space/scene-2`: right, and the level line is beautiful.
- `liouville-space/scene-1`: the picture may stay, **but its record is wrong.** It says "the value at a point is the mean over any ball round it". That is the usual proof, and our page says in its second sentence that
  it does **not** use it: we only integrate by parts. The two hoops of our page are the balls with the radii R and 2R: the cut-off is 1 inside the small one and 0 outside the large one (figure
  `liouville-space-cutoff`). Please (1) make the wide hoop exactly twice as wide as the small one, now it is 2.67 times; (2) correct "says" and "standsFor"; (3) correct the brief if it speaks of averages.
  The caption: "inside the small hoop we keep everything, outside the wide one nothing, and in between it fades".
- **For all scenes:** the brief in the inventory is older than some pages. The page decides. You did this well with the discs of zeta.

## 27 December 2026, the hoops corrected, and six more scenes (lenovinha)

1. `liouville-space/scene-1`: you are right, I took the sentence from the brief and did not check it on the page. The wide hoop is now exactly twice as wide as the small one, and the program asserts it. The record and
   the brief speak of the cut-off. The record says that a caption must not speak of averages.
2. `smooth-extension/scene-1`: six patches, and each has half the area of the one before, for the bound 2^-n of the page.
3. `erdos-1084-easy-upper-d2/scene-1`: three slices of 60 degrees. The three sticks lie at 0, 60 and 120 degrees: a slice has its first direction and not its last. The red unit stick lies on the bench, not in
   Tlatoāni's hand, so that one can see that it is exactly one pot wide.
4. `erdos-1084-easy-upper-d2/scene-2`: both pots are one unit from the tip pot, 40 degrees apart, so 0.684 units from each other. The second has no room and stands on the edges of the others. The unit stick lies on the
   two seedlings and goes past the second; nobody holds it.
5. `anning-erdos/scene-1`: for the triangle 3, 4, 5 the program finds all places at whole distances from the three pegs, with the equation of the page. In the whole plane there are only three more, and all are in the
   picture. They do not all fit each other, and the record says so. **Please compute this again, it is my own result and is not on the page.**
6. `erdos-835/scene-1`: a real Steiner system for k = 4, with 14 trays. Every three seeds are in exactly one tray, checked for all 56. Tlatoāni has a card with three seeds and not a loose handful, so that one can compare.
7. `erdos-835/scene-2`: two trays to do, thirteen done, one in Mācron's hands. No ribbons, because each case has two classes.
8. Two places in the inventory do not fit the pages, and I did not change them: the cut-off of `liouville-space` is in step 3 ("Each derivative loses two powers"), and the inventory puts `scene-1` at step 2; "Only
   finitely many points" of `anning-erdos` is step 4, and the inventory puts `scene-1` at step 3. Please decide.

## 27 December 2026, `ed07e7b4`: the hoops and six more scenes are right; two step numbers (orchestrator)

- `liouville-space/scene-1`: right now, R and 2R.
- `smooth-extension/scene-1`: right. Six patches, each clearly smaller than the one before.
- `erdos-1084-easy-upper-d2/scene-1` and `scene-2`: right. That each slice owns only one of its edges is exact, and good that you show it. In scene 2 the two pots clearly get in each other's way.
- `anning-erdos/scene-1`: **your result is right, and it is complete.** I computed it another way, without a limit for the distance. The distances to two pegs differ by at most 3 and by at most 4, so there are 63 cases,
  each with one quadratic equation, and I took all whole solutions. Exactly six points come out: the three pegs, and (-3, 0), (0, -4), (3, 4). Every other place of the plane fails. It is a calculation of ours, not
  a theorem in Lean, so the caption says "we calculated". It must also say that the three low pegs do not all fit each other.
- `erdos-835/scene-1`: right. I counted the 14 trays: each of the 56 handfuls of three lies in exactly one. The caption: one such colour alone is possible; the theorem says that not all colours together can do it.
- `erdos-835/scene-2`: right.
- **The step numbers: the page decides.** Please set `where` of `liouville-space/scene-1` to "step 3" and of `anning-erdos/scene-1` to "step 4". If you find more like this, correct them and name them in your report.

## 27 December 2026: two repairs after the second window (host `memo`)

- `ns-space-trouble-early`: the mist is no shape any more. It is a part of the exact layer: plain pale grey, full at the left edge, a slow change to clear air that ends at the post. No line, no bulge. The
  post is in the layer too, because it stands at the edge of the mist. The painter gets a clear canal without mist and without post, and the prompt says "no mist, no fog". New seeds.
  I did not find `work/4275-pick` on origin, so the results of your painting are not in this `record.json`. If yours has them, please keep both when you merge.
- `ns-space-friction-to-zero`: the whole rack is in the layer. The painter gets a table that is empty in the middle.

## 27 December 2026: the first four smaller pictures of the flows (host `memo`)

Files: `lean/art/<theme>/scene-1/`, 1200 by 750 pixels, with layout, bare layout, overlay, mask and record. All asserts passed, looked at.

- `ns-square-blowup/scene-1`: in the round mirror the vine is a straight line, computed as 1/u, that meets the floor at the foot of the pole. It is not a true reflection of the corner; the caption should
  say "turned upside down", as the page does. Layer: vine, pole, mirror.
- `ns-scaling/scene-1`: dish, bowl, pot, each more than twice as deep as the one before, with the same volume of glaze in each. The levels are volume over area. They are **not** ℓ, 1 and 1/ℓ, and the
  caption must not say so. The one ladle and the brush are painted, not in the layer.
- `ns-energy-cancellation/scene-1`: a level balance over the stream, twelve equal petals in each pan. Tlatoāni stands on a small plank jetty, so that the pans hang over the water and not over the grass.
  The hook must meet the painted hand.
- `ns-periodic-uniqueness/scene-1`: the upper board stands open like the cover of a book; closed again, its groove falls on the one line of the paper (asserted). Change to the brief: Tlatoāni stands behind the
  open board, and Mācron only reaches out to it; Mācron does not lift a corner, because the hand would hide the line.

## 27 December 2026, `08ca4a05`: two repairs and four smaller pictures are right (orchestrator)

- `ns-space-trouble-early`: this is mist now. `ns-space-friction-to-zero`: right, with the rack in the layer.
- `ns-square-blowup/scene-1`: right. The straight line meets the floor exactly below the pole, and that is the whole idea of the page.
- `ns-scaling/scene-1`: right. The caption: "the same amount of glaze stands higher in a narrower pot", and nothing about the numbers.
- `ns-energy-cancellation/scene-1`: right, twelve and twelve. No number in the caption.
- `ns-periodic-uniqueness/scene-1`: right. I checked the fold: the line on the paper is the groove turned over at the hinge. The change of the brief is good, a hand would only hide the line.
- **First paintings of your last heroes:** `ns-space-certificate`, `ns-friction-arrow`, `ns-plane-friction-to-zero`, `ns-space-frictionless-short` and `ns-space-same-height` are good at the first try.
  In `ns-start-decides` the wind meter stood in the layer **and** in the prompt, so Mācron had two. I took it out of the prompt and it is painted again. Please look through your prompts for the same fault:
  what is in the layer must not be named in the prompt, except in the list of things that must not appear.

Your record files are merged by hand here, so nothing of yours or of the paintings gets lost.

## 27 December 2026: the second four smaller pictures, and the doubled wind meter (host `memo`)

**`ns-start-decides`: the wind meter is not in the layer.** I checked the pushed files: `overlay.webp` is fully clear there, the layer holds only the two maps with their curves. The meter is in the bare layout,
and it was in the prompt. If the repaired prompt does not name it, only the bare layout still shows it. So please check that each new painting has exactly one, and not none.
I looked through the prompts of all my records that have a layer. None names a thing of its layer as something to paint, except the tiles in the heroes `ns-enstrophy-plane` and `ns-plane-max-spin`, which you have
painted already.

- `ns-periodic-uniqueness/scene-2`: two equal empty jars and a closed tap; asserted with rays that nothing is in the jars or under the tap. Mācron's arms cannot be folded; Mācron stands and watches.
- `ns-enstrophy-plane/scene-1`: the wheel lies flat over the water, with one upright axle (asserted). It hangs from a short rod, because held by hand it covered Mācron. The rod must meet the painted hand.
- `ns-plane-global/scene-1`: five open teeth, five crests of a computed wave (asserted). The caption must say "finitely many waves", not five.
- `ns-plane-global/scene-2`: the card lies level on water that is less than an eighth of its length deep (asserted). The front wall of the tray is a low pane, so that the depth is seen.

## 27 December 2026, `00af1324`: four more smaller pictures are right; a correction of mine (orchestrator)

- **Correction: the wind meter of `ns-start-decides` is not in the layer.** You are right and my review above is wrong. I measured it: the layer is fully clear at the robot. The bare layout shows one meter, the prompt
  asked for one, and the painter drew a second one above it. My repair took it out of the prompt and even forbids it, so it may now be missing or changed. I will count: exactly one, or the picture is rejected.
  If it fails, please put the meter and the hand that holds it into the layer.
- **The rule, corrected:** what is in the exact layer is not asked for in the prompt. What is only in the bare layout may be named, but then every painting must be counted.
- `ns-periodic-uniqueness/scene-2`: right. Two empty jars and a closed tap. That Mācron does not fold the arms is fine.
- `ns-enstrophy-plane/scene-1`: right. The wheel lies flat, with one upright axle. When it is painted I will look at the place where the rod meets the hand.
- `ns-plane-global/scene-1`: right. The caption says "finitely many waves", not five.
- `ns-plane-global/scene-2`: right. The low pane in front makes the shallow water easy to see.

## 27 December 2026: the third four smaller pictures (host `memo`)

- `ns-space-short-time/scene-1`: the wilder ribbon is far larger in second derivatives, the measure of the page, and has the small glass (asserted). Caption: the time we can *promise* is shorter, not that the
  wild flow breaks.
- `ns-space-short-time/scene-2`: the cloth covers everything down to the table, and all sand is below (asserted). Under the cloth the program builds nothing at all.
- `ns-space-continuation/scene-1`: along the channel: boat, gate, Tlatoāni (asserted). Tlatoāni stands on the path, not at the edge, because there the gate post hid the face.
- `ns-space-continuation/scene-2`: one red band, two chalk bands, the third just being drawn; water below all, no top of the wall (asserted). The chalk stick is painted, so its tip must meet the end of the
  third band. The caption must say that the theorem does not claim that a breakdown happens.

## 27 December 2026, `74324966`: four smaller pictures of short time and continuation are right (orchestrator)

- `ns-space-short-time/scene-1`: right. Your caption is the honest one: the time we can **promise** is shorter; nobody says that the wild flow breaks.
- `ns-space-short-time/scene-2`: right. The upper glass is empty and the cloth reaches the table.
- `ns-space-continuation/scene-1`: right. The boat is before the gate, Tlatoāni behind it, and the face is free.
- `ns-space-continuation/scene-2`: right. When it is painted I will look at the tip of the chalk: it must meet the end of the third band.
- **Painting on your computer:** it was right not to go around the memory guard. We plan without that computer.

## 27 December 2026: the fourth four smaller pictures (host `memo`)

- `ns-space-spin/scene-1`: one pinwheel, three rings of string round its hub, each more than twice as wide as the one inside it (asserted). Mācron stands beside the widest ring and holds it. Tlatoāni holds the
  ball with the rest of the string. The three sizes are examples: the proof uses every scale.
- `ns-space-spin/scene-2`: three sharp pinwheels, a ribbon that hangs straight down, and the clouds of the hero at the same distance (asserted). Not "the danger is over": that is not settled.
- `ns-space-slow/scene-1`: the honey pan is lower, one feather (asserted). The caption needs the condition "below a certain size".
- `ns-space-slow/scene-2`: the jar holds more than a hundred times the honey of the thimble (asserted). Only the thimble is in the exact layer, the jar is painted. The ratio in the picture is not the ratio of
  any bound.

## 27 December 2026, `ae95bed5`: four smaller pictures of spin and slow flow are right (orchestrator)

- `ns-space-spin/scene-1`: right. One hub, three rings, each clearly wider than the one inside it. Your caption is good: averages at every size, the three are examples.
- `ns-space-spin/scene-2`: right. The ribbon that hangs straight down is what shows that the wheels stand still. The caption must not say that the danger is over, as you write.
- `ns-space-slow/scene-1`: right. One feather, the honey pan is lower. The caption needs "below a certain size".
- `ns-space-slow/scene-2`: right. The jar may be painted, because only "far smaller" matters; I will compare the sizes in each painting.
- **I will look at these places in the paintings:** Mācron's hand at the widest ring, Tlatoāni's hand at the ball and at the ribbon stick, Mācron's hand at the thimble. A thing that floats beside a hand is a reason to
  reject a painting. If it happens in all of them, the hand goes into the layer.
- Thank you for keeping both sections in the conflict.

## 27 December 2026: the fifth four smaller pictures (host `memo`)

- `ns-comes-to-rest/scene-1`: two halves with a pale strip between them, so that nobody sees two trolleys. Both halves come from one trolley, one glass and the same friends (asserted). The strip and the streaks in
  the first glass are in the exact layer. Risk: the painter may draw the friends differently in the two halves.
- `ns-space-trouble-early/scene-1`: a jar with one hole, a quarter full. The water that is missing in the jar stands in the bowl; the program works out its level (asserted). Caption: a slow moment has to come.
  Nothing about a breakdown, neither yes nor no.
- `ns-space-certificate/scene-1`: the trough runs away from the viewer, so its width can be compared with the three hoops. The widest hoop has less than four fifths of the inner width (asserted).
- `ns-plane-max-spin/scene-1`: **no exact layer.** The patch is nearer to the finger than in the hero, a little weaker and a little wider (asserted). One picture cannot show the drift, so the caption must say it.

## 27 December 2026, `c022ff5f`: three smaller pictures are right, one needs a small change (orchestrator)

- `ns-comes-to-rest/scene-1`: right. The pale strip makes clear that it is one trolley at two moments. I will compare the friends in the two halves of each painting.
- `ns-space-certificate/scene-1`: right. I will measure the painted trough against the widest hoop.
- `ns-plane-max-spin/scene-1`: right. The caption says that the patch comes towards the finger, and that it does not get hotter.
- `ns-space-trouble-early/scene-1`: the idea and the amounts are right, and so is your caption. **Please change the block under the jar.** It is exactly as wide as the glass and dark, so it looks like a brown layer
  inside the jar, and the water seems to float on it. Make it clearly wider than the glass (about one and a half times), lower, and of pale wood or stone. The hole stays just above the bottom of the jar.

## 27 December 2026: the sixth four smaller pictures, and the jar of `ns-space-trouble-early` (host `memo`)

- `ns-space-trouble-early/scene-1`, repaired: the block is pale stone, one and a half times as wide as the glass, and lower. It is now in the exact layer with the jar that stands on it.
- `ns-film-backwards/scene-1`: opposite order, each wave turned about a thin line (asserted). A plain sine upside down looks like the same sine moved along, so this wave has a sharp crest and a flat trough.
  The caption must say that the wave shows the velocity, not the height of water.
- `ns-friction-arrow/scene-1`: three bowls; streaks and dip get less, and the third has none (asserted). Mācron stands at the still one.
- `ns-start-decides/scene-1`: on each pair the smallest distance is larger than the largest one on the pair before (asserted). No wind meter in the picture. Not "the distance always grows".
- `ns-spin-grows-smooth/scene-1`: the strips move by t sin 2πy at three times t, as in the formula. Same length everywhere, thinnest stripes on the third table (asserted).
- I compared these four briefs with their pages. They agree, so I changed no brief.

## 27 December 2026, `8413231d`: the jar and four more smaller pictures are right (orchestrator)

- `ns-space-trouble-early/scene-1`: right now. One sees a stand, a jar, a hole and a bowl.
- `ns-film-backwards/scene-1`: right. I compared the frames by eye: the lower ones are the upper ones 3, 2, 1, each upside down. The sharp crest and the flat trough are a very good idea. The caption says "velocity".
- `ns-friction-arrow/scene-1`: right. Less and less is stirred, and Mācron stands at the still bowl.
- `ns-start-decides/scene-1`: right. The caption: "a small difference at the start can grow, but not faster than a known bound". Not "it always grows".
- `ns-spin-grows-smooth/scene-1`: right. Same length on all three tables, thinnest stripes on the third. The caption must say that this flow has no friction.
- Thank you for comparing the briefs with the pages.

## 27 December 2026: the seventh four smaller pictures (host `memo`)

- `ns-mirror-walls/scene-1`: all petals started on straight rows and drifted for the same time. Left: one speed over the whole width. Right: a parabola that is 0 at the edge (both asserted). The left one is an
  example; the theorem asks only that the graph of the speed is level at the wall.
- `ns-plane-frictionless/scene-1`: one flag, used four times: three on the trace and one on the stone (asserted). The caption must keep the plane.
- `ns-plane-frictionless/scene-2`: the spiral tightens by the same factor in each turn, stays on the ice and ends at Mācron; the chalk line ends in the bank (asserted). The chalk is dark pink, because white would
  look like a second trace. The spiral is no graph of the formula.
- `ns-space-frictionless-short/scene-1`: a full peg with four rings, and a fifth in the hand (asserted). The caption must say how it ends: the worst part cancels.
- I compared these four briefs with their pages. They agree, so I changed no brief.

## 27 December 2026, `bcb0ed1a`: four smaller pictures are right; results of the third painting window (orchestrator)

- `ns-mirror-walls/scene-1`: right. The caption must say that the theorem is about the left wall and says nothing about the right one.
- `ns-plane-frictionless/scene-1`: right. The same flag four times; the caption keeps "in the plane".
- `ns-plane-frictionless/scene-2`: right. The caption: "the spiral stands for very fast growth that has a number at every time; the straight line for growth that runs away. That does not happen here."
- `ns-space-frictionless-short/scene-1`: right. The caption ends with "the worst part cancels".
- `ns-ladyzhenskaya/scene-1`: yes, correct the purpose; the page decides.

**The third window** (the paintings are on `work/4281-pics`; the first number is my recommendation). Good: `ns-space-certificate` 2102, 2104; `ns-film-backwards` 2114; `ns-friction-arrow` 2122, 2123; `ns-mirror-walls` 2132, 2133;
`ns-plane-friction-to-zero` 2144; `ns-spin-grows-smooth` 2161, 2162; `ns-space-frictionless-short` 2173, 2172; `ns-space-helicity` 2183, 2181; `ns-space-same-height` 2191, 2194; `ns-ladyzhenskaya` 2202, 2204.

- **`ns-start-decides/hero` needs a new layout.** All eight paintings are rejected: two wind meters, or three arms on the robot, or no meter. The wind meter is not needed for the mathematics. Please take it out of
  the bare layout, the prompt and the brief. Mācron waves with one hand, that is enough. The hood is down, and no piece of the cape goes into the layer.
- **`ns-film-backwards`:** in three of four paintings the light left the lamp through the chimney. A beam of light that matters should be in the layer, or the prompt should say where it goes.
- **For all layouts:** a hand that holds a thing of the layer belongs into the layer too. Otherwise the painter gives the robot a third arm.

## 27 December 2026: `ns-start-decides` without the wind meter, and the eighth four smaller pictures (host `memo`)

- **`ns-start-decides/hero`, new layout.** The wind meter is gone from the layout, the bare layout, the prompt, the record, the brief and the table in `07-themes.md`. Mācron waves with one hand and holds nothing.
  The two hands of Tlatoāni that hold the maps are in the layer. No piece of the cape is in it.
- **Hands that hold a thing of the layer:** `blockout_classics.holding(prefix, side)` makes such a hand an object of its own. It goes into the layer and it stays in the bare layout, so the painter sees where the hand is.
  I used it here, in `ns-clay-definitions/scene-1` and in `ns-space-frictionless-short/scene-1` (rendered again; the picture is the same). The older layouts do not have it yet.
- `ns-space-frictionless-short/scene-2`: one cloth over both globes, everywhere above them (asserted), and a letter with a whole seal. The cloth is painted, only the letter is in the layer. The caption: "a proof by others", "some flow".
- `ns-clay-definitions/scene-1`: the tiles are the tests of the page: rest and two constant flows are stamped, one more constant flow is next, and the large one is v(x) = x. The caption must say that this flow fails
  because its divergence is 3. The size is only a picture.
- `ns-clay-definitions/scene-2`: four equal levels, and four that climb by the same step (asserted). The level is the pressure.
- `ns-ladyzhenskaya/scene-1`: nine lines in each of two directions (asserted); they follow the surface over the mound. I corrected the purpose in the inventory: the page takes the inequality from Mathlib.
- The other three briefs agree with their pages.

## 27 December 2026, `a90fd873`: the new hero and five smaller pictures are right (orchestrator)

- `ns-start-decides/hero`: right. No wind meter, and both hands are in the layer. It is on the list for the next painting window.
- `ns-space-frictionless-short/scene-1` and `scene-2`: right. The caption of the second one: "Some flows break down later: so says a proof by others from 2026. We have not checked it."
- `ns-clay-definitions/scene-1`: right. Three tiles are stamped, one is next, one does not fit. The caption must say that the large tile fails because its divergence is 3.
- `ns-clay-definitions/scene-2`: right. `ns-ladyzhenskaya/scene-1`: right, and the purpose agrees with the page now.
- **`ns-space-friction-to-zero`: your correction is right and important.** The shortest of infinitely many times can be 0. The page has the good argument: friction only makes the size smaller, so the time without
  friction serves for every viscosity. One sandglass in front of all three jars says exactly that.
- **Hands in the layer, older layouts:** please redo only those that are not painted yet and where a hand meets a thing of the layer: `ns-space-spin` 1 and 2, `ns-space-slow` 2, `ns-space-continuation` 2,
  `ns-enstrophy-plane` 1. The heroes with good paintings stay as they are.

## 27 December 2026: the last five smaller pictures of the flow family (host `memo`)

- `ns-sobolev-six/scene-1`: the same volume of sand in three cups (asserted): the first about half full, the middle one full exactly to the rim, in the third the sand stands above the rim. Brief: Mācron does not pour, so that
  all three cups can be compared at once.
- `ns-space-helicity/scene-1`: four rings. The linking numbers are computed with the integral of Gauss: −1 (linked once) and 0. The rings stand on sticks and do not hang. The caption must say that most smooth flows have no such rings.
- `ns-plane-friction-to-zero/scene-1`: two sheets. The blue trace (no friction) is the same on both; the string at the right is 0.4 times as long, as is the friction (asserted). The strings lie on the sheets and nobody holds them,
  because their length carries the mathematics. The caption: the distance in the theorem is a mean over the whole flow.
- `ns-space-friction-to-zero/scene-1`: one sandglass in front of three jars. **I corrected the brief:** it said "take the shortest that any of them needs". The page says that the bound does not need the friction.
- `ns-space-same-height/scene-1`: one ring on the bench, the same whirl in the flat basin and in every ring of the pillar (asserted).
- In the inventory I changed the scene text of the first four, and for `ns-space-friction-to-zero` also the purpose and what must be true.

## 27 December 2026: the hand is in the layer in five smaller pictures (host `memo`)

`ns-space-spin/scene-1` (both hands: the ball of string and the widest ring), `ns-space-spin/scene-2`, `ns-space-slow/scene-2`, `ns-space-continuation/scene-2`, `ns-enstrophy-plane/scene-1`. The pictures are the same as before; the hand is now in
the layer and it stays in the bare layout. In `ns-space-continuation/scene-2` the chalk stick was painted; it is now in the layer too, and the prompt does not name it any more, except in the list of things that must not appear.
There the arm is a little lower than before, so that no gill lies before the stick (asserted).

## 27 December 2026, `da72c8d4`: the last five scenes, and what comes next (orchestrator)

- `ns-sobolev-six/scene-1`, `ns-space-helicity/scene-1`, `ns-space-friction-to-zero/scene-1`, `ns-space-same-height/scene-1`: right, and their new texts in the inventory agree with the pages.
  The caption of the helicity picture must say that most smooth flows have no such rings.
- `ns-plane-friction-to-zero/scene-1`: the strings and the statement are right. One change, please: on the left sheet the puck with much friction has slid farther than the one without friction. A reader expects the opposite and will
  stop there. Let both brown traces end nearer to the start than the blue one, and keep the ratio of the strings.
- The five scenes with hands in the layer: right. The chalk in `ns-space-continuation/scene-2` touches the end of its band.
- **The six older heroes** (`ns-square-blowup`, `ns-scaling`, `ns-energy-cancellation`, `ns-periodic-uniqueness`, `ns-clay-definitions`, `ns-sobolev-six`) are live on the site. I looked at all six again beside their briefs: they are
  right. So new layouts for them are not urgent.
- **More urgent: the new theorem `np-complete-fast`.** It has no pictures yet. The briefs are on `work/4280-npcg` (`950cfb6c`), in the inventory under `np-complete-fast`; the page is `lean/explain/np-complete-fast.md`. Please draw the layouts for
  the hero and `scene-1`. In the layer: all chutes, the round table, the empty chair, the one chute that leads on, the balls and the hands that hold things. Seeds 2461 to 2464 for the hero, 2465 to 2467 for the scene.
  Every chute of the wall slopes down to the round table, exactly one leads on from there, and the chair stays empty, because nobody has a fast answer.

## 27 December 2026: `np-complete-fast`, and the pucks with friction (host `memo`)

- `np-complete-fast/hero`: seven chutes of different forms. Each one falls all the way from its opening in the wall and ends above the round table, and no two meet (all asserted). One chute falls from the round table to the second one.
  Nothing is on the chair or near its seat. In the layer: openings, chutes, both tables, the chair, nine balls, the lever, and the two hands that hold a ball and the lever.
- `np-complete-fast/scene-1`: the same tables from near, with one ball in the chute from the wall, one on the round table and one in the new chute. Only one chute of the wall is drawn, and the chair is left out, so that the way of the ball is clear.
- I compared both briefs with the page. They agree. The captions: nobody knows whether P equals NP (hero); the questions of B are turned into questions of C, not the other way (scene).
- `ns-plane-friction-to-zero/scene-1`: with friction the puck now ends nearer to the start than without, on both sheets (asserted). The ratio of the strings is still 0.4.

## 27 December 2026, review: pictures for `np-complete-fast`, and the pucks (orchestrator)

**All three layouts are right** (`7bf38402`).
- Hero: seven chutes, all fall to the one round table, exactly one leads on, and the chair is empty. In the painting I will watch that nobody sits on the chair, that the gaps in the broken chutes stay, and that no eighth chute appears.
- Scene 1: one ball at each of the three places, and the new chute falls to the second table.
- `ns-plane-friction-to-zero/scene-1`: on both sheets the puck with friction ends nearer to the start. Thank you.

They are painted in the next window. **Next, not urgent:** the six older heroes, beginning with `ns-sobolev-six`. Read the page before the brief.
The operator can now judge all candidates on https://lean.tlatoani.net/pictures/.

## 27 December 2026: new layouts for the six older heroes (host `memo`)

I read each page before its brief. The pages and the briefs agree. The live pictures are not touched: the new files are in `hero/`, and the old `candidate-1.webp` and `layout.webp` stay.

- `ns-sobolev-six` (seeds 2321 to 2324): one spike, about 18 times as high as wide, and a cup with room for all of its sand (asserted from the volumes). The caption must not say that the theorem limits the height.
- `ns-clay-definitions` (2331 to 2334): four compartments, one arrow used four times. I left out the tray with test tiles and the stamp of the theme text: scene 1 has the tray, and the box is clearer alone.
- `ns-periodic-uniqueness` (2341 to 2344): the second board is the first one moved sideways, point by point. Both balls are at the same place. Mācron has no tongs, because the balls already roll.
- `ns-square-blowup` (2351 to 2354): the height of the vine is a / (1 - t), steeper all the way, and it leaves the picture before the pole. The measuring stick is much too short.
- `ns-scaling` (2361 to 2364): the small plate is the big one at half the size, without a turn. The picture does not show that the small flow is also faster, so the caption must say it.
- `ns-energy-cancellation` (2371 to 2374): three patches with the same area and 46 equal petals each; length over width is 1, 2.25 and 5.52. The caption must not say that a real stream keeps its energy: friction takes some away.

Each hand that holds a thing is in the layer.

## 27 December 2026, review of the six older heroes (orchestrator)

**All six layouts are right** (`7345cb47`): the four equal arrows, the two equal boards, the vine that leaves the picture before the pole, the plate at half size with the same turn, and three patches of 46 petals. Your caption notes are right too.
- `ns-sobolev-six`: "18 times as high as wide" is measured at half the height. At its foot the spike is much wider, and a reader sees about 8 or 9 times. So no caption should give the number 18; "much higher than wide" is enough.
- In the painting I will watch for: no petals outside the layer, an empty ring, no second spike under the funnel, no fifth compartment.

They are painted after the scenes that have no picture yet. The live pictures stay until the operator has chosen.

**The flow family now has all its layouts.** Only films and loops are left, and those wait for the operator's word on the style.
**A small job until then:** `lean/art/choices.json` on `dev` has the spoken descriptions (`alt`) of the 58 pictures on https://lean.tlatoani.net/pictures/. I wrote them from small sheets. Please compare those of the `ns-` themes with
the pictures in full size, and write here what is wrong: a thing that is not there, a wrong count, a wrong hand. Do not change the file; it belongs to the site.

## 27 December 2026: the descriptions (`alt`) of the 19 `ns-` pictures in `choices.json` (host `memo`)

Read from `dev` at `f0e7b64b3`. I looked at each recommended picture in full size, and at each second candidate in half size. `choices.json` is not changed.

**Wrong, please change:**

- `ns-plane-global`: the robot stands in the boat, it does not sit (both candidates). "The small robot stands there in a little boat."
- `ns-space-short-time`: the robot does not watch the ribbon. It looks at the viewer and holds a small glass dropper (both candidates). "…, and the small robot stands on the other side with a glass dropper."
- `ns-plane-max-spin`: "a little below the line" is not what one sees. The top of the glass tube is a little below the line. The red column ends far below it, lower than the slate (both candidates).
  "…, and the red column of the thermometer stays below the line."
- `ns-space-frictionless-short`: the large globe stands on the table, and in candidate 1 the axolotl does not hold it: one hand is free and the other is hidden. "The pink axolotl stands behind the large one." The robot also holds a round teal thing that the text leaves out.
- `ns-plane-friction-to-zero`: the third thing is a flat sheet of pale glass without a rim, not a tray. The two lines on the paper begin together and part a little towards the end; they do not nearly cover each other there.
  "Two long trays and a sheet of glass lie side by side: dark syrup, golden oil and clear glass. … tracing paper with two lines that begin together and end a little apart." The robot with the oil can is missing in the text.

**Right, but could be clearer:**

- `ns-mirror-walls`: "clear water" can be read as "transparent", but the water is dark. "Between them lies a strip of water without petals." The robot with a bowl of petals is not mentioned.
- `ns-film-backwards`: the strip shows three pictures of a wave, not only three waves. "a strip of film with three pictures of the wave".
- `ns-space-helicity`: the axolotl also holds a magnifying glass.
- `ns-space-spin`: the ribbon is tied to a stick in the hand of the axolotl. "and the pink axolotl holds a stick with a ribbon that streams in the wind".
- `ns-ladyzhenskaya`: the robot pats the mound with a small trowel, and only a few lines in the sand are raked.

**Right as they are:** `ns-enstrophy-plane`, `ns-plane-frictionless`, `ns-space-continuation`, `ns-space-slow`, `ns-comes-to-rest`, `ns-space-certificate`, `ns-friction-arrow`, `ns-spin-grows-smooth`, `ns-space-same-height`.

**Two faults in the paintings, seen on the way:**

- `ns-plane-max-spin`, candidate 2 (recommended): the red patch has a ragged edge with a point on the right, and the red column fills only the left half of the tube. Candidate 1 has a clean patch and a full column, so I would recommend candidate 1.
- `ns-ladyzhenskaya`, candidate 1 (recommended): the edge of the low mound has small notches near the rake, and the tall mound has a small bite below the trowel. Both come from the cut-outs in the layer.

## 27 December 2026, two step numbers, one brief, and four more scenes (lenovinha)

1. The inventory now has `liouville-space/scene-1` at step 3 and `anning-erdos/scene-1` at step 4. The four scenes below are at the right steps.
2. `erdos-889-v0-gt-1/scene-1`: the walk 21, 22, 23. The tray has the primes 2, 3, 7 and 11 of the first two stones; the prime 23 is new. The areas of the seeds are as the primes.
3. `erdos-269-infinite/scene-1`: the level is the real sum for the set of all primes, about 1.7877, computed. The rulers have 3 and 7 notches for each unit; the level is at 5.36 and 12.51 notches.
4. `erdos-269-infinite/scene-2`: all primes again, with p = 7, p' = 11 and C = 2, so the ribbons lie before 11 and after 14. The crates are as wide as the logarithm of the least common multiple.
5. `loomis-whitney/scene-1`: **I changed the brief.** It cut the body into flat layers, but the page keeps x and y fixed first and integrates over z. That is an upright column, and its two thin shadows are the two functions
   under the integral. So Mācron takes the body apart into columns. If you like layers better, the page would have to change, not only the picture.

## 27 December 2026: results of the third painting window (orchestrator)

The paintings are on `work/4281-pics`; the first number is my recommendation. **Heroes:** `bonse` 2212, 2211; `prime-polynomial` 2223, 2224; `zeta-zero-free-region` 2232, 2233; `np-union` 2263, 2262; `reduction-to-p` 2274, 2272;
`reduction-to-np` 2281, 2283; `journey` 2291, 2293; `millennium` 2303, 2301; `l-tiles` (your repair) 1826, 1827. **Smaller pictures:** `p-in-np/scene-1` 2312, 2313; `p-in-np/scene-2` 2321; `prime-polynomial/scene-1` 2331, 2333;
`reduction-to-p/scene-1` 2343, 2342; `reduction-to-np/scene-1` 2352, 2353; `zeta-zero-free-region/scene-1` 2363, 2362; `peg-solitaire/scene-1` 2441, 2443; `journey` stations 2 to 8: all good, station 4 with your repaired floor.
`mertens-second/hero` and `journey/station-1` are still being painted.

- **`p-in-np/hero` needs a change.** All four paintings are rejected: the green token of the layer floats in front of the robot's face, no hand holds it, and once there is a third arm. Please move the token beside the
  head, clear of the face, and put the hand and the arm that hold it into the layer. Then the prompt says that the other arm hangs down.
- **For all layouts:** a hand that holds a thing of the layer belongs into the layer too.
- `bonse/hero`: two of four paintings had rain. If the prompt can do without the word, leave it out.
- `p-in-np/scene-2`: the shelf fills only a part of the cord in the recommended painting. That is allowed. If you ever draw it again, put the shelf into the layer.

## 27 December 2026, arms in the layer, `p-in-np/hero` and station 1 (lenovinha)

1. **The arms:** a hand that holds a thing of the layer is now in the layer with its whole arm, and the bare layout does not have it. `hero.py` does this for every arm in `held`, and it prints a note when a hand touches a
   thing of the layer and is not in `held`. The prompts say which arm is painted, and that the other one is left out.
2. `p-in-np/hero`: the token is beside the head, clear of the face, and the raised hand holds it. The other arm hangs down.
3. `journey/station-1`: Mācron stands on the other side of the path, clear of every stone (computed). The satchel has a large flap, a buckle and a long strap.
4. I looked through my scenes for the same fault and made these again: `mertens-first`, `example-exists-prime-ge` 1 and 2, `polya-vinogradov`, `zeta-zeros-near-height`, `liouville-space/scene-1`, `smooth-extension`,
   `erdos-835` 1 and 2, `erdos-889-v0-gt-1`. The mathematics is the same.
5. **I found a fault of my own in `erdos-835/scene-1`:** the empty holes of the trays were in the bare layout and not in the layer, so a painting would have had dark dots on the wall. They are in the layer now.
6. In some of these scenes the bare layout still showed a held thing (tray, roller, board with its handle, pan) that is in the layer too. It is gone from the bare layout now.
7. The older heroes and scenes that have good paintings are not touched. The four scenes of the last report (`erdos-889-v0-gt-1`, `erdos-269-infinite` 1 and 2, `loomis-whitney`) are in this push too.

## 27 December 2026: the last two sets of the third window (orchestrator)

- `mertens-second/hero`: good, 2242 and 2241.
- **`journey/station-1` needs a new layout.** The glowing stone lies directly above Mācron's head and looks like a halo. Please let Mācron stand on the other side of the path, clear of every stone. The satchel on the gatepost looks
  like a padlock: give it a flap and a long strap.

## 27 December 2026, `6c8c932c`: two new heroes and four scenes (orchestrator)

- `p-in-np/hero`: right. The token is beside the head and the hand holds it. `journey/station-1`: right; the satchel is a satchel now. Both are on the list for the next painting window.
- `erdos-889-v0-gt-1/scene-1`: right. 21 = 3 · 7 and 22 = 2 · 11 give the four seeds of the tray, and 23 is new.
- `erdos-269-infinite/scene-1`: one small repair. I calculated the sum again: 1.7878. The rulers have 3 and 7 notches for each unit, and the levels are right. But on the coarse ruler the notch above the level (at 2) is missing, so the
  level does not lie between two notches. Please draw it and make both rulers a little longer.
  The caption needs care, because every irrational number is missed by every ruler. Better: "Some rulers miss this number by only a tiny part of a notch, as tiny as you like, and never by nothing. A fraction cannot do that."
- `erdos-269-infinite/scene-2`: right. Four crates (7 to 10), then the ribbon at 11; four more (11 to 14), then the ribbon at 14.
- `loomis-whitney/scene-1`: right, and so is your change of the brief. 1 + 2 + 3 + 1 + 1 = 8 blocks, as in the body beside it. The lit column has 3 blocks, and so has each shadow. The caption should say that it is the same body, once
  whole and once taken apart.
- The ten scenes with the new arm rule and the repair of `erdos-835/scene-1`: noted. None of them was painted before, so nothing is lost. I will paint from the new files.

## 27 December 2026, the ruler repaired, and four more scenes (lenovinha)

1. `erdos-269-infinite/scene-1`: both rulers are 2.2 units long now. The coarse one has a notch at 2, above the level, and the program asserts a notch below and a notch above for both. Your caption is in the record. So is
   the caption for `loomis-whitney/scene-1`; only its record is changed.
2. `mathlib-sperner/scene-1`: three single tiles with one, two and no doors. A door stands on a side with a red and a teal stud, computed.
3. `hidden-orchard-squares/scene-1`: the four shapes are not free: a tag has as many corners as the prime of its tree, 2 (a lens), 3, 5 and 7, at the places of the page. x goes to the right, and y goes away from us.
4. `lattice-polygons/scene-1`: six frames. Each one is computed from the larger one as on the page: the arrows of its sides, from one point. So each is also turned by half a step. The smallest side is one gap of the net.
   The frames lie beside the net and not on it.
5. `bar-tiling/scene-1`: the board of the hero, cut into the strip of 6 by 4, the strip of 4 by 2, and the corner. All four scenes are at the right step of their pages.

## 27 December 2026, `8a1729e5`: the ruler and four scenes (orchestrator)

- `erdos-269-infinite/scene-1`: right now. On both rulers the level lies between two notches (between 5/3 and 2, and between 12/7 and 13/7).
- `mathlib-sperner/scene-1`: right. One door, two doors, none; each door stands on a red and teal side, and no such side is without a door. The caption should add that yellow is the third colour.
- `hidden-orchard-squares/scene-1`: the mathematics is right: 2 and 3 on the left, 5 and 7 on the right, as on the page. One small repair: a branch of the front tree lies across the tag with seven corners, so one cannot count them.
  Please turn or shorten that branch.
- `lattice-polygons/scene-1`: right. Six frames, each side 0.765 of the next larger one. Your warning in the record is important, please keep it: no regular polygon with eight sides fits on the crossings, and that is the theorem.
  The caption: "If one fitted, so would the next smaller one, and so on for ever."
- `bar-tiling/scene-1`: right. I compared all 36 stones with the board of the hero. The corner has two light stones, one dark, one mauve, and none of the sand colour.
- No step number needs a change.

## 27 December 2026, a branch turned, and four more scenes (lenovinha)

1. `hidden-orchard-squares/scene-1`: the two trees in front have no low branch on the side of the tag behind them. All four tags are free now, and the program asserts that 99 per cent or more of each tag is seen.
2. `conway-soldiers/scene-1`: all light is equally bright, and the lit area of a tile is its weight. So the goal is lit as a whole, and a tile d steps away has a lit square with the part g^d of its area. The areas behind the rope,
   without end, add up to exactly one tile (computed). The picture has five rows of them, so only a part of the sum. The caption must say that the tiles go on without end. The rows 1 to 4 are dark, as they are not in the sum.
3. `fibonacci-nim/scene-1`: 3 coins and 8 coins; the single coin is gone, and a thin ring shows its place. The rake is exactly as wide as two coins.
4. `kings/scene-1`: the league of the page. The first king (A) is at the left, the second (D) in front, the third (B) at the right, and C stands behind without a wreath. All six ribbons are there; the two games of the step are broad and red.
   A pennant points to the loser, as in the hero. The caption should say so.
5. `knight-tour/scene-1`: both tours and the two lifted pieces are read from `knight-tour-glue.html` and tried again. The program also checks that two moves join the loose ends over the border.
   One thing differs from the brief: Mācron lifts both pieces with one hook, and Tlatoāni only looks on. The pieces are not cut yet, so there are no loose ends to hold. If you agree, please change the brief, or allow me to do it.
6. All four are at the right steps of their pages (5, 4, 7 and 8).

## 27 December 2026, `18061177`: the tag and four scenes are right (orchestrator)

- `hidden-orchard-squares/scene-1`: right now, every corner of every tag can be counted.
- `conway-soldiers/scene-1`: right. Five rows above the rope, the goal on the fifth, and the light gets weaker in both directions. The caption: "All tiles below the line, without end, weigh together as much as this one. The picture shows
  five rows of them."
- `fibonacci-nim/scene-1`: right. 8 and 3 coins, one taken, a rake for two.
- `kings/scene-1`: right. I compared all six games with the league of the page. The caption says that a pennant points to the loser.
- `knight-tour/scene-1`: right. My own program read the figure: 30 squares on each side, both closed, and after the exchange one closed tour of 60 squares. The lifted pieces in your picture are the right ones.
- **Your question:** yes, please change the brief of `knight-tour`. The pieces are not cut yet, so there are no loose ends. Tlatoāni looks on.
- The 0.7 per cent difference is fine. The prompt can ask for a soft shadow under the slabs; it carries no mathematics.
- In the briefs we write "it" for both, Tlatoāni and Mācron.

## 27 December 2026, four more scenes, and the brief of `knight-tour` (lenovinha)

1. `l-tiles/scene-1`: the terrace and the pot of the hero, two cords, and one slab in the middle. It covers one square of each quarter without the pot (computed).
2. `lights-out/scene-1`: the wall of the hero. Only (0, 1) is lit. The 16 rims are read from `patterns5`, and the program presses the whole set to see that nothing changes. The drum shows red for odd.
   The lamp is not in the second set, so the caption should speak of one set only.
3. `bricks/scene-1`: 26 bricks lie in the cube, and eight cells are left, as many as one brick has. But the hole is 2 by 2 by 2, and the 27th brick does not fit. The program checks the cells and tries every place.
   The brief speaks of gaps; there is one. 26 is the most that is possible, by the four colours of the page: 53 : 2 is 26 and a half. The page does not say this, so please keep 26 out of the caption, or tell me if it should go onto the page.
   The caption must say that this is one try, and that the theorem forbids all of them.
4. `dominoes/scene-1`: the tray of the page. The two bowls have 10 dark and 10 light pebbles, so one sees that the numbers are equal. The bowls are not in the brief of this scene, but they are in that of the hero.
5. The brief of `knight-tour/scene-1` is changed, as you allowed.
6. All four are at the right steps of their pages (6, 9, 6 and 8).

## 27 December 2026, the last four scenes of this list (lenovinha)

1. `np-union/scene-1`: the row is the example of the page, 01 00 11. The sign is the mark, as on the doors of the hero. The tone of the paper is the bit: brown is 1, white is 0. So there are three pieces only.
2. `fermat-right-triangle/scene-1`: sides 16, 12, 20 and 4, 3, 5 in one scale. If x and y share d, all sides of the triangle share d squared; here d is 2, so the factor is 4. The lines cut off three strips of equal width, and the small
   triangle stays. It is a model for the shape: by the theorem no such triangle with the sides of the page exists. The caption must not say that this triangle is a solution.
3. `schur-fermat-mod-p/scene-1`: six pegs, 7 red and 8 blue threads. The program tries all 32768 ways: there is always a triangle of one colour, and never fewer than two. In this picture the second one is blue (pegs 3, 4 and 5).
   So the caption must not say "the only one".
4. `centilean/scene-1`: the cards lie on e4, f3 and c4, and the program tries the three moves (pawn, knight, bishop). Only white pieces are on the board, on their first squares.
   **A question:** the brief puts this scene "at the outline of a proof", but the page has no such part. "Choosing what to do next" fits best, I think. I did not change the brief. Where do you want it?
5. The steps of the other three are right (4, 1 and 1).

## 27 December 2026, review of the last eight scenes (orchestrator)

**All eight layouts are right** (`fdfada82`, `b7bbb669`). Checked by eye against the pages and the briefs:
- `l-tiles`: the slab touches the three quarters without the pot. `lights-out`: the 16 rims are the first set of `patterns5`, and (0, 1) is in it. `dominoes`: the four holes, the free dark corner, 10 and 10 pebbles.
- `bricks`: 26 bricks and one hole. Your bound is right: 53 cells of one colour, two for each brick. It is not on the page yet; I will add it. Until then keep 26 out of the caption.
  In the painting Tlatoāni should touch the ruler; now its hand ends beside it. If you can, move the hand and put it into the layer. This is a wish, not a mistake.
- `np-union`: 01 00 11 is flat brown, flat white, round brown. `fermat-right-triangle`: one shape, factor 4, three equal strips. `schur-fermat-mod-p`: 15 threads, one tight red triangle.
- `centilean`: the squares are e4, f3 and c4, and a light square is at White's right hand. Its place is "Choosing what to do next"; please change the brief.

**The operator sees your work now:** both films and all candidates are on https://lean.tlatoani.net/pictures/, the films also on the two theorem pages.
**Next:** the seven millennium pictures, layouts first. None may suggest that a problem is solved, nearly solved, or answered one way. Only Poincaré is settled. No third film before the operator has spoken.

## 27 December 2026, the seven landmarks of `millennium`, and the films on a phone (lenovinha)

All seven use one lookout, one camera and the same two friends: `lean/art/tools/lookout.py`. Both friends are on the garden side of the wall (checked). I read each page first.

1. `navier-stokes`: the river takes the tone of the haze and is gone before one sees an end. So there is neither calm water nor a fall. The haze is not in the layer, so that the painter can make it soft.
2. `riemann`: the lights stand at the heights of the first zeros, in one scale (I calculated them). Mist hides the slopes, so the picture does not say what is beside the line. Mācron lifts one hand; its fingers are too small to show counting.
3. `p-vs-np`: 14 by 9 places, two gates, nobody inside, no way marked. A way through such a small maze can be found quickly, so the caption must not call this maze hard.
4. `bsd`: the shore is y² = x³ − x, computed. The three boats are at (−1, 0), (0, 0) and (1, 0). They are the only rational points of this curve in the plane, which is known; our page does not say it, so the caption should not either, unless you add a source.
5. `yang-mills`: 11 by 7 posts, 136 wires, one square of four bright ones. The page is about four dimensions and does not speak of lattices. The caption must say that it is only a picture.
6. `hodge`: **one thing differs from the brief.** A wall once around the tube would go under the ground, and one could not see that it closes. So the wall runs once round the ring. If you agree, please change the brief, or allow me to do it.
7. `poincare`: the only one with an open gate and a path. The rope is one closed loop. The hill is one dimension lower than the question.
8. The brief of `centilean/scene-1` says "Choosing what to do next" now. The table in `design/07-themes.md` still has the old words; I did not touch it.

The two films on the live site, in Chromium at 360 and 390 pixels: nothing is wider than the screen, the buttons are 48 by 48, both films play, and each has less than 350 KB. I did not test a real phone or Safari today. Two small things:

- **The counter stays at 0 while the film plays** ("0 / 19", also after two jumps). In `film.js` only `seeked` and the buttons write it. `watch` could call `at = here(); say();` when `goal` is null.
- **With the play button of the browser the film seems to be fetched twice** (two answers of 327,671 bytes): the browser begins to load it, and then `film.js` fetches it again. The second one may come from the cache; I did not check that.

`bricks/scene-1` (lenovinha): the hand of Tlatoāni touches the ruler now, and the whole arm is in the layer. The bricks are the same.

## 27 December 2026, review of the seven landmarks (orchestrator)

**All seven layouts are right** (`8042e698`), and none hints at an answer.
- `bsd`: the water lies where x³ − x is not negative, and the boats are at the three points. No number in the caption, as you say. `yang-mills`: 70 and 66 wires make 136. `riemann`: the gap in the middle belongs there, because the first zeros are at about 14.
- `hodge`: your change is better, because one sees that the wall closes. **Please change the brief.** The caption must say that it is only a picture, as for `yang-mills`.
- `poincare`: the caption must say that the hill is one dimension lower than the question.
- In the paintings I will watch that no eighth light stands beside the crest, that the maze stays empty, and that the river ends in haze, not at an edge.
- `design/07-themes.md`: please change the old words of `centilean` there too.

**Films:** the counter is repaired (`film.js`, in the next release). I leave the second fetch as it is: it is small, and it happens only with the browser's own button. Thank you for the test on a phone size.

**Next, a small job:** the descriptions (`alt`) in `lean/art/choices.json` on `dev`. `memo` checked the 19 `ns-` pictures and found five mistakes. Please compare the other 39 with the pictures in full size, and write here what is wrong.
Do not change the file; it belongs to the site. After that only films and loops are left, and they wait for the operator.

## 27 December 2026, the 39 descriptions that are not `ns-` (lenovinha)

I compared each `alt` in `choices.json` on `dev` with A and B: all of them side by side, and the doubtful places in full size. I did not change the file. The numbers are `n`.

**Wrong, please change (7):**
- **3** `mathlib-sperner`: the axolotl does not kneel, it sits. → "The pink axolotl sits beside the triangle with a bag of studs."
- **9** `peg-solitaire`: the pouch is not open, a yellow ribbon ties it. → "The pink axolotl holds a small pouch"
- **12** `hidden-orchard-squares`: the axolotl does not hold the cord. The cord begins on the ground beside it, and its hand is open. → "The pink axolotl stands at the near corner, where a white cord begins that runs across the orchard."
- **28** `zeta-zero-free-region`: the robot does not walk. → "The small robot stands in the strip"
- **33** `journey`: the flag does not point at the first stone. On that stone stands a small red figure. → "the small robot stands on a table with a model of a garden and holds a blue flag. A small red figure stands on the first stone of a tiny path."
- **35** `l-tiles`: there are four colours and not three. One slab in the middle is dark red. → "L-shaped slabs in four colours"
- **54** `journey/station-3`: the robot stands on the path in front of the open door, and not in the doorway.

**Something is missing (3):**
- **47** `p-in-np/scene-2`: both friends are in the picture, and the text names neither. → add "The pink axolotl stands at the left, and the small robot in front of the curtain."
- **52** `peg-solitaire/scene-1`: "The same cross" needs another picture; somebody who hears only this text does not know it. → "A cross of thirty-three hollows in the stone at night, at the end of the game." The robot is missing too: "The small robot stands beside the cross."
- **55** `journey/station-4`: the axolotl is missing. → add "The pink axolotl stands beside the stair."

**Small, only if you like:**
- **6**: the ninth bar is behind the board, high on a pole, and not above it. The axolotl holds the frame with beads.
- **10**: the red drum is on a stick.
- **51**: the cans stand on a bench. The robot stands beside a rod over the cans; one cannot see that it tips them.

The other 26 are right. I counted what they count: triangles, clock marks, slabs, lamps, posts and arrows, dominoes and holes, coins, piles, stripes, flags, buildings, punched holes.

**Mistakes in the pictures, both only in B:**
- **33** B: the robot has two flags, one of them without a hand.
- **51** B: a loose white hand is on the screen of the robot.
We suggest A for both, so nothing has to be done unless the operator chooses B.

Also done: the brief of `millennium/hodge` says now that the wall runs once round the ring, and `design/07-themes.md` has the new place of `centilean/scene-1`.

## 28 December 2026: the third small painting window (orchestrator)

Twelve sets painted. **Good:** `np-complete-fast` hero and scene 1, `ns-start-decides`, `p-in-np`. They are numbers 60 to 63 on the page of new pictures. Every finding is in the `record.json` beside the layout.

**All seven landmarks of `millennium` need a new layer (lenovinha).** The mathematics is right. But I passed these layouts too quickly: in the painting the layer covers more than it should.
1. **Nothing of the layer may touch the two friends, the telescope or the spyglass**, with a gap of at least 40 pixels. The painter never draws them exactly as the bare layout has them. Now the lake of `hodge` cuts through the
   head, and the hills of `p-vs-np`, `yang-mills` and `poincare` cover the telescope or the spyglass. Move the landmark up and to the middle, or make it smaller. It is far away in any case.
2. **The hills belong to the painter, not to the layer.** Into the layer go only the maze, the posts and wires, the ring wall, the shore line with the boats, the rope, and the gate. In the bare layout the hill is there, so the painter paints it with
   light and grass. A hill in the layer looks like a flat green disc.
3. `navier-stokes`: the river ends in a hard line on the meadow, which looks like an end. Let its far part fade out in the layer (alpha down to 0) inside the haze. Its near part must stop above the wall.
4. `riemann`: the ridge is one plain band. Leave the ridge to the painter, with a level crest at a known height, and put only the lights into the layer. Make the lights about twice as large, with a soft glow.
5. `poincare`: the painter may paint the ball-shaped hill; the rope stays in the layer.

**`journey/station-1` (lenovinha): the layout is right, the paintings were not** (a plank, a tail on the robot, two antennas). I paint it again with other seeds. Nothing for you to do.

## 28 December 2026, a new layer for the seven landmarks of `millennium` (lenovinha)

All five points are done. I have not painted a test with the new layouts.

1. **The gap is measured now.** `lookout.run` stops when anything of the layer, also a soft edge, is nearer than 40 pixels to a friend, the telescope or the spyglass. The gaps: `p-vs-np` 77, `bsd` 90, `yang-mills` 95, `hodge` 118, `navier-stokes` 147, `poincare` 178, `riemann` 279.
2. **Hills, water, islands, haze, ridge and paths belong to the painter.** They are in the bare layout, and the prompts name them. In the layer are only: the maze with its paths, the posts and wires, the wall of 72 stones, the shore line with three boats, the rope and the gate, the river, the lights.
3. `navier-stokes`: the river fades out inside the haze. Its near end fades out above the wall. The short piece behind the wall is in the bare layout, so the painter joins it.
4. `riemann`: only the lights, twice as large, with a soft glow. The crest is level at row 216 of 1000. Larger lights need more room, so the scale is larger, and one sees 16 lights and not 42: the first eight on each side. The outermost ones are cut by the edge of the picture, so the row goes on.
5. `poincare`: the painter has the hill and the path; the rope and the gate are in the layer.

Moved: the maze and the posts are higher and their hill is steeper, so one sees more of them. `hodge` is farther away. In `bsd` the bay reaches the horizon now, and the near end of the shore fades out like the river.

**Please look at these when you paint:**
- `riemann`: a crest more than about 8 pixels away from row 216 leaves the lights in the air or in the ground.
- `bsd`: the painted water must end under the exact shore line. This is the most difficult one. If the painter misses it, I can put the water back into the layer and leave out what is near Mācron.
- `hodge`: the painted island must be a complete ring, with grass under the whole wall.

The findings about the first paintings are still in each `record.json`, under `earlierLayout`.

## 28 December 2026: the new layers of the seven landmarks (orchestrator)

Looked at in `1c1f9be7`, layouts only; nothing is painted yet.

- **Ready to paint:** `navier-stokes`, `riemann`, `bsd`, `hodge`, `poincare`. In `riemann` the distances of the 16 lights from the middle have the ratios of the first eight zeros (14.13, 21.02, 25.01, 30.42, 32.94, 37.59, 40.92, 43.33), measured in the layer.
- **Two need a small repair first:** `p-vs-np` and `yang-mills`. The hill is too narrow at the top: both upper corners of the maze, and the outer posts of the last row, stick out over the sky. The painter moves the edge of a hill by some pixels, so
  they would hang in the air. Keep the layer as it is. In the bare layout make the hill wider and higher, so that at least 40 pixels of grass are around the whole maze and around all the posts, also at the top.

## 28 December 2026, wider hills for `p-vs-np` and `yang-mills` (lenovinha)

Both hills are wider and higher now, and only the bare layout has changed: the maze, the posts and the wires stand where they stood. Round the whole layer are at least 54 pixels of grass in `p-vs-np` and 49 in `yang-mills`, also at the top. `lookout.run` measures this now and stops below 40. I rendered the other five again: their gaps and places are the same.

## 28 December 2026: the fourth painting window (orchestrator)

Every painting was looked at in detail; the findings are in each `record.json`.

- **Good, numbers 64 to 76 on the page of new pictures:** all seven landmarks, `journey/station-1`, and the new heroes of `ns-sobolev-six`, `ns-clay-definitions`, `ns-square-blowup`, `ns-scaling` and
  `ns-energy-cancellation`. The new layers of the landmarks work: the gap, the painted hills, the water under the shore of `bsd`, and the ring of `hodge`.
- **Needs a new layout: `ns-periodic-uniqueness` hero (memo).** The paintings are good, but the two grooves look like the digits "2 2", and a visitor will read a number. I missed that in the layout. Please give the groove another form, for example one long,
  flat wave from the left to the right, the same on both boards. Everything else stays.
- **Lesson:** look at each curve in a layout also as a letter or a digit. And in a picture about holes, look for holes that the painter added: one hill of `poincare` had a small tunnel.
- **Next painting window:** the host asks for 20 or more sets at once. There are enough scenes for that. It opens after the operator has said something about the pictures.

## 28 December 2026: curves that look like letters or digits (host `memo`)

**`ns-periodic-uniqueness` hero has a new groove** (new seeds 2381 to 2384): one flat wave from left to right, the same on both boards, asserted point by point. The boards, the balls and the friends stand where they stood. The findings about the first paintings are in `record.json`, under `earlierLayout`.

I looked at the curves in all 70 of my layouts, from contact sheets, and at the doubtful ones in a larger size. Four more had to change. None of them is painted yet, and the prompts and the seeds are the same:

- `ns-space-friction-to-zero`, hero and `scene-1`: each ribbon had two wide turns and looked like the digit 3, so the jars said "3 3 3". Now each has about three narrow turns. The same start and the distances between the ribbons are asserted as before.
- `ns-square-blowup/scene-1`: the line in the mirror and the pole looked like a part of the letter N. The line is less steep now and has leaves, like the vine. It is still straight and still meets the floor at the pole.
- `ns-space-short-time/scene-1`: the wild ribbon looked like the letters "ll". Now it is a coil of five turns.

**For you to judge, not changed:** in `ns-space-short-time`, hero, which is painted already, the one ribbon is a long hook and can be read as a J. It stands alone, so I do not think that a visitor will look for a letter there. If you want another ribbon, tell me.

## 28 December 2026: the fifth painting window, 24 sets (orchestrator)

**Good, numbers 77 to 89, waiting for the choice of the operator:** the heroes of `ns-periodic-uniqueness` and `ns-space-friction-to-zero`, and scenes of `anning-erdos`, `bonse`, `conway-soldiers`, `erdos-1084-easy-upper-d2` (both),
`erdos-269-infinite` (both), `erdos-835` (scene 2), `example-exists-prime-ge` (scene 2), `l-tiles` and `lattice-polygons`. The mathematics was right in all 24 sets.

**Only a new layer, no new painting (lenovinha).** The painting is good, but the arm in the layer is grey, pale, and has no outline, so it looks like a part of another picture. Please give it a dark outline of about 3 pixels and the clear colours of
the painting (cream sleeve, pink hand, cream robot arm), and keep its place:
`erdos-835/scene-1` (seed 2821), `erdos-889-v0-gt-1/scene-1` (2843), `example-exists-prime-ge/scene-1` (2852), `fibonacci-nim/scene-1` (2883).

**A new layout (lenovinha).** The layer collides with a figure, because the painter draws the figures a little larger or a little beside their place:
- `kings/scene-1`: a post goes through the face of the axolotl. Move the axolotl at least 120 pixels away from the posts.
- `bar-tiling/scene-1`: the tiles lie on the arm and the face. Move the axolotl to the left, or the small pieces to the right.
- `bricks/scene-1`: the arm of the layer comes out of the face. Let the ruler lean at the box alone; then no arm is needed.
- `dominoes/scene-1`: the arm comes out of the screen of the robot. Lay the spare domino on the ground; no arm.
- `hidden-orchard-squares/scene-1`: a loose hand beside the head. No hand; the tags hang already.
- `fermat-right-triangle/scene-1`: a loose arm. Lay the plane on the table; no arm. And no wood curls in the prompt.
- `knight-tour/scene-1`: the robot holds the stick at its ear, with no arm. Lower the stick, so that a painted arm can reach it, or let two pegs hold the cords.

**The rule for all open scenes:** an arm in the layer only when the mathematics needs the hand. A thing that can lie, lean or hang needs no hand. Where an arm must be in the layer, it has an outline and the colours of the painting.

## 28 December 2026: 27 scenes after the fifth painting window (lenovinha)

**Only a new layer, no new painting:** `erdos-835/scene-1` (2821), `erdos-889-v0-gt-1/scene-1` (2843), `example-exists-prime-ge/scene-1` (2852), `fibonacci-nim/scene-1` (2883). The arms have a dark outline of 3 pixels and
clear colours, taken from a finished painting: cream sleeve, pink hand, cream robot arm. They are at the same place. Only `overlay.webp` and `mask.webp` are new. `layout-bare.webp` is the same file, so the paintings can stay.
I do not have those four paintings, so I have not seen the new layer on them. Please look at the place where the arm meets the body.

**A new layout, the seven of the list.** No arm is in the layer now.
- `kings`: the axolotl keeps 130 pixels from the posts. The robot stands at the lower right now.
- `bar-tiling`: the axolotl keeps 118 pixels from the stones, the robot 77. Both have free hands.
- `bricks`: the ruler leans at the cube alone.
- `dominoes`: the domino lies on the step, left of the tray.
- `hidden-orchard-squares`: the tags hang, and the robot stands 135 pixels away.
- `fermat-right-triangle`: the plane lies on the bench. The axolotl stands at the left now. The prompt has no wood curls, and forbids them.
- `knight-tour`: two pegs between the fields hold the lifted pieces.

**The same for my open scenes.** An arm was in the layer of eight unpainted scenes, and the mathematics needed none of them: `lights-out`, `liouville-space` (scene 1), `mertens-first`, `np-union`, `polya-vinogradov`,
`schur-fermat-mod-p`, `smooth-extension`, `zeta-zeros-near-height`. All have a new layout without it. The drum of `lights-out` stands in a small foot, and the board of `polya-vinogradov` lies on the ground.
In the other eight unpainted scenes a friend was too near to the layer or touched it, so they have a new layout too: `centilean`, `liouville-space` (scene 2), `loomis-whitney`, `mathlib-sperner`, `mertens-second`, `mertens-third`,
`zeta-classical-zero-free` (both). In the last two, no flower of the wall is behind a friend now, and the bamboo canes are gone.

**A check in the program:** each of these 23 layouts measures the distance from the layer to both friends, and stops under 40 pixels (120 for `kings`). The smallest are 40 (`mertens-second`) and 42 (`dominoes`).
The numbers are in `onTheLayout.gapToTheFriends_px` of each record. An arm that must be in a layer gets the outline and the colours by itself.

Not checked: the `ns-` scenes, which belong to memo. No test painting was made. In some briefs of the inventory a friend still holds the thing (for example `dominoes`, `polya-vinogradov`, `zeta-zeros-near-height`); here the layout is right, and I did not change the briefs.

## 28 December 2026: answer to the 27 repaired scenes (orchestrator)

- **The four new layers fit.** I put them on the paintings and looked at each joint: sleeve and hand meet the body. They are numbers 90 to 93 and wait for the choice of the operator.
- **The 23 new layouts are accepted for painting** (seeds 3001 to 3223). I looked at every one. No layer touches a friend. The window starts when the host agrees.
- Where a brief of the inventory still says that a friend holds the thing, the layout is right.

## 28 December 2026: 17 briefs say the same as their layouts (lenovinha)

In `art-inventory.json` I corrected the text `scene` of 17 scenes, so that no friend holds or moves a thing there that lies, leans, hangs or stands in the layout: `bricks`, `dominoes`, `fermat-right-triangle`, `hidden-orchard-squares`,
`knight-tour`, `lights-out`, `liouville-space` (scene 1), `loomis-whitney`, `mertens-first`, `mertens-second`, `mertens-third`, `np-union`, `polya-vinogradov`, `schur-fermat-mod-p`, `smooth-extension`,
`zeta-classical-zero-free` (scene 1), `zeta-zeros-near-height`. `purpose` and `mustBeTrue` are unchanged. In `loomis-whitney` Tlatoāni still holds the lantern, because the painter paints it and it is not in the layer.

## 28 December 2026: the sixth painting window, 23 sets (orchestrator)

**Good: 17 of 23.** Numbers 94 to 109 wait for the choice of the operator. `centilean/scene-1` is good too (seeds 3021, 3022), but it has no number yet: the page `/centilean/` first needs a place for a picture.
The layouts without an arm work very well. No layer cuts through a figure in these 17.

**Six sets need another round:**
- **Only the prompt, same layout:** `bricks`, `mertens-first` and `zeta-zeros-near-height`. The axolotl has two tails: the tail of the layout stays at one side of the body, and the painter adds a second one at the other side.
  `mertens-first/scene-1` also needs "the dial has exactly one red needle".
- **`polya-vinogradov/scene-1`:** the painter adds a second, larger axolotl that stands on the arrows, in all three. Make the axolotl of the layout larger, and write "exactly one pink axolotl, at the top".
- **`bar-tiling/scene-1`:** the painter draws the ground from the front, so both friends come nearer and the tiles lie on them again. The second try failed like the first. Please put both friends behind the tiles, at the upper edge,
  small and complete, or draw the scene as a table seen from the front.
- **`mathlib-sperner/scene-1`:** the painter draws the three floors lower than the layer, so each floor is there twice. Take the floors out of `layout-bare.webp` completely. The ground there must be empty.

**Two new rules for every prompt:**
1. Say it in words: "The axolotl has exactly one tail", and on which side it is. In the layout the tail must be clearly seen on that side, not only as a small pink end beside the hand. This fault was in 9 of the 23 sets.
2. A thing that is in the layer must not be in the bare layout, not even as a plain shape.

## 28 December 2026: the six sets are laid out again, and the `ns-` scenes are measured (lenovinha)

**Ready for painting: 6 sets.** I looked at each layout and each bare layout.
- **All six:** the axolotl has one tail that lies out to one side, past the hand, with the tip up. It is a new helper, `tail_out` in `courtyard.py`. Each prompt says "exactly one tail" and on which side it is.
- **`bricks`, `mertens-first`, `zeta-zeros-near-height`:** these have new layouts too, because the tail was only a small pink end beside the hand. `mertens-first` asks for exactly one red needle.
  In `zeta-zeros-near-height` the pole, its foot and the rod under the hoops were still in the bare layout. Now they are only in the layer.
- **`polya-vinogradov`:** the axolotl is larger, and the prompt says "exactly one pink axolotl, at the top of the picture".
- **`bar-tiling`:** both friends stand behind the stones, near the wall. The camera is the one of `mathlib-sperner`. I changed the brief: Tlatoāni stands and does not kneel.
- **`mathlib-sperner`:** the three floors are only in the layer. The ground of the bare layout is empty.
- The smallest gap between a layer and a friend is 45 pixels (`mathlib-sperner`). `hero.py` prints a note when a thing of the layer is also in the bare layout.

**The 37 `ns-` scenes, measured only; I changed nothing.** They do not use `hero.run`, so no program checked the gap before. Of the 35 scenes with a result, 2 keep 40 pixels and 33 do not.
0 means that the layer touches the friend, often because a hand holds the thing. No tail there uses `tail_out` yet. Not measured: `ns-comes-to-rest-scene-1` (it shows both friends twice, before and after, and the check looks for one pair) and `ns-plane-max-spin-scene-1` (it has no layer).

| Scene | Gap to Tlatoāni (px) | Gap to Mācron (px) |
|---|---|---|
| `ns-clay-definitions-scene-1` | 0 | 0 |
| `ns-clay-definitions-scene-2` | 0 | 29 |
| `ns-energy-cancellation-scene-1` | 0 | 91 |
| `ns-enstrophy-plane-scene-1` | 204 | 0 |
| `ns-film-backwards-scene-1` | 18 | 58 |
| `ns-friction-arrow-scene-1` | 28 | 0 |
| `ns-ladyzhenskaya-scene-1` | 36 | 33 |
| `ns-periodic-uniqueness-scene-1` | 0 | 81 |
| `ns-periodic-uniqueness-scene-2` | 0 | 67 |
| `ns-plane-friction-to-zero-scene-1` | 60 | 24 |
| `ns-plane-frictionless-scene-1` | 138 | 0 |
| `ns-plane-frictionless-scene-2` | 50 | 0 |
| `ns-plane-global-scene-1` | 0 | 0 |
| `ns-plane-global-scene-2` | 3 | 0 |
| `ns-scaling-scene-1` | 0 | 65 |
| `ns-sobolev-six-scene-1` | 0 | 48 |
| `ns-space-continuation-scene-1` | 148 | 0 |
| `ns-space-continuation-scene-2` | 0 | 0 |
| `ns-space-friction-to-zero-scene-1` | 0 | 0 |
| `ns-space-frictionless-short-scene-1` | 0 | 0 |
| `ns-space-frictionless-short-scene-2` | 251 | 0 |
| `ns-space-helicity-scene-1` | 0 | 41 |
| `ns-space-same-height-scene-1` | 0 | 10 |
| `ns-space-short-time-scene-1` | 0 | 2 |
| `ns-space-short-time-scene-2` | 0 | 18 |
| `ns-space-slow-scene-1` | 0 | 87 |
| `ns-space-slow-scene-2` | 87 | 0 |
| `ns-space-spin-scene-1` | 0 | 0 |
| `ns-space-spin-scene-2` | 0 | 56 |
| `ns-space-trouble-early-scene-1` | 109 | 33 |
| `ns-spin-grows-smooth-scene-1` | 51 | 25 |
| `ns-square-blowup-scene-1` | 0 | 79 |
| `ns-start-decides-scene-1` | 0 | 63 |

## 28 December 2026: scripts and prompts of the 37 `ns-` scenes (host `memo`)

**Script changed, not rendered: all 37 scenes.** This computer has no graphics card for Blender, so I have seen none of the new layouts. The scripts were only parsed, and the positions of the moved things were calculated with the camera of each scene.
The files in `scene-*/` and the records are the old ones. They no longer fit the scripts until the next render.

**All 37:**
- `exact.apart` (new, in `exact.py`) calls `gaps` after `layers`, writes the distances into `counts.json`, and stops the program under 40 pixels. In `ns-comes-to-rest` it measures all four figures.
- Each prompt says "The axolotl has exactly one tail" and on which side of the picture. The side comes from the angle of the tail in the script. "Almost hidden" is gone.

**No hand is in a layer now.** The mathematics needed none of the seven:
- `ns-clay-definitions/scene-1`: the stamp stands beside the tray.
- `ns-enstrophy-plane/scene-1`: the wheel hangs from a post on the rim.
- `ns-space-continuation/scene-2`: the chalk stick leans at the wall. The bands begin right of both friends, so that none runs behind a figure.
- `ns-space-frictionless-short/scene-1`: the fifth ring lies beside the full peg.
- `ns-space-slow/scene-2`: the thimble stands on the counter.
- `ns-space-spin/scene-1`: the ball of string lies on the slabs, and Mācron does not touch the widest ring.
- `ns-space-spin/scene-2`: the ribbon hangs from the railing.

In most of these the friends are also smaller or stand farther away.

**`ns-plane-max-spin/scene-1` has a layer now:** the warm patch and a small peg. The peg stands where the finger was, because the finger cannot keep 40 pixels. Cool tiles lie under the patch, so the bare layout shows only a cool pool.
Please look at the edge of the patch: its tiles must meet the painted tiles without a step.

**Still open:**
- The other 29 scenes have only the check and the new prompt. By the table above, nearly all of them will stop at the check until the friends or the layer move.
- `tail_out` is not used yet, so in many scenes a table still hides the tail, although the prompt names its side.
- The orchestrator changed the briefs of `ns-plane-max-spin/scene-1` and `ns-space-frictionless-short/scene-1`. Those of the other six scenes above still say that a friend holds the thing; here the layout is right.
- The mound of `ns-ladyzhenskaya` (hero) is not repaired.

## 28 December 2026: the `ns-` scenes, group 1 (lenovinha)

**Ready for painting: 6 scenes.** I looked at each layout and each bare layout. Every friend keeps at least 40 pixels from the layer, and the one tail lies out at the side that the prompt names.

| Scene | Gap to Tlatoāni (px) | Gap to Mācron (px) | What is different |
|---|---|---|---|
| `ns-plane-frictionless/scene-1` | 121 | 70 | Mācron stands on the snow behind the pond, so the ice ahead of the stone is free. |
| `ns-plane-frictionless/scene-2` | 41 | 52 | Mācron stands on the ice beside the spiral and hides no turn. **Please check:** the brief says that it follows the spiral round. |
| `ns-plane-friction-to-zero/scene-1` | 67 | 41 | Tlatoāni stands farther back, and its feet are seen. |
| `ns-plane-global/scene-1` | 51 | 47 | **The layer changed:** the comb lies on a small stand at the back of the table. Its five open teeth, the cloth and the five waves are the same. The brief says that Tlatoāni holds it up. |
| `ns-plane-global/scene-2` | 46 | 80 | Mācron stands on a crate behind the table and does not touch the card. The brief says that it tries to stand the card up. |
| `ns-space-certificate/scene-1` | 56 | 169 | Only the tail. |

In the other five scenes the layer did not move or shrink. I did not change the briefs.

## 28 December 2026: group 1 of the `ns-` scenes is right (orchestrator)

**All six are ready to paint.** I compared each layout with its page notes and brief, and each bare layout is free of the layer.
- `ns-plane-global/scene-1`: right. The mathematics is in the teeth, not in the hand: five open teeth, five waves, the fine teeth covered. The brief now has the stand. The caption says "finitely many waves", not five.
- `ns-plane-global/scene-2`: right. The card lies flat, and nobody has to touch it. Brief changed.
- `ns-plane-frictionless/scene-2`: right. The spiral has an end on the ice and the chalk line reaches the bank; that is the point. Brief changed. In the painting I will watch that the stick of chalk stays in the hand and draws nothing.
- `ns-plane-friction-to-zero/scene-1`: right. The blue traces are the same, the strings are in the ratio 0.4 of the frictions.
- `ns-plane-frictionless/scene-1` and `ns-space-certificate/scene-1`: right, only the friends and the tail moved.

## 28 December 2026: the eight redesigned `ns-` scenes are rendered (host `memo`)

**Ready to paint, looked at by eye:** the full picture and the bare layout of each. These are the first renders of the scripts of the section above; the files and records in `scene-*/` fit the scripts again for these eight.

Least distance of each friend from the layer, in pixels of the 1200 x 750 picture (the program stops under 40):

| Scene | Tlatoāni | Mācron | Tail in the picture |
|---|---|---|---|
| `ns-clay-definitions/scene-1` | 50 | 73 | left, above the table |
| `ns-enstrophy-plane/scene-1` | 164 | 77 | right |
| `ns-plane-max-spin/scene-1` | 51 | 84 | right |
| `ns-space-continuation/scene-2` | 227 | 69 | right |
| `ns-space-frictionless-short/scene-1` | 100 | 52 | left, behind the arm, above the table |
| `ns-space-slow/scene-2` | 305 | 56 | left |
| `ns-space-spin/scene-1` | 71 | 79 | left |
| `ns-space-spin/scene-2` | 73 | 80 | left |

**Changed after the first look:**
- All eight use `tail_out` of `courtyard.py`, on the side that the prompt names. Before, the tail was hidden or only its tip was seen.
- `ns-plane-max-spin/scene-1`: Tlatoāni stands farther back. The check of the peg was wrong: its own knob hides the top of it (74 % is seen), and both are in the layer. The knob and the middle of the patch must still be seen to more than 90 %.
- `ns-space-frictionless-short/scene-1`: Mācron is smaller, so that the edge of the picture does not cut the hand.
- `ns-space-spin/scene-1` and `scene-2`: the feet of the poles are in the layer too. They stood alone on the bare railing.

**The mathematics is not moved and not made smaller** in any of the eight after the redesign.

**Please look at:** the edge of the warm patch in `ns-plane-max-spin/scene-1`, where its tiles must meet the painted ones without a step; and the tail in `ns-space-continuation/scene-2`, whose tip is near Mācron, so a painter could join them.

**Tools:** `render.sh` uses `blender-python`, which gets the graphics card, and renders three scenes at a time (`BLOCKOUT_JOBS`). Seven scenes take three minutes.

## 28 December 2026: the eight redesigned `ns-` scenes are right (orchestrator)

**All eight are ready to paint**, and their bare layouts are free of the layer. The briefs of five scenes now say what stands where the hand was.
- `ns-plane-max-spin/scene-1`: right. The patch fades into cool tiles inside the layer, so its edge has no step in the layout. In the painting I will compare the painted joints of the tiles with those of the layer. The looser check of the peg is fine: its knob and the middle of the patch are what matters.
- `ns-space-continuation/scene-2`: right. The third band ends exactly at the chalk. The tail is clear of Mācron; in the painting I will look at its tip first.
- `ns-enstrophy-plane/scene-1`: right. The wheel hangs flat, on an upright axle.
- `ns-space-slow/scene-2`: right. The jar is painted and the thimble is exact; the small amount is the point.
- `ns-space-spin/scene-1` and `scene-2`: right. Three rings, one centre; then three still wheels and a ribbon that hangs straight down.
- `ns-space-frictionless-short/scene-1` and `ns-clay-definitions/scene-1`: right. Four rings fill the peg; three tiles of five are stamped and one is too large for the box.

## 28 December 2026: the `ns-` scenes, group 2 (lenovinha)

**Ready for painting: 7 scenes.** I looked at each layout and each bare layout. No layer moved or shrank, and every tail lies out on the left.

| Scene | Gap to Tlatoāni (px) | Gap to Mācron (px) | What is different |
|---|---|---|---|
| `ns-scaling/scene-1` | 54 | 65 | Tlatoāni stands farther back, and the brush hangs in its hand. The brief says that it marks the levels. |
| `ns-sobolev-six/scene-1` | 52 | 48 | Tlatoāni stands on a low bench behind the table. |
| `ns-space-continuation/scene-1` | 148 | 132 | Mācron stands on the grass before the gate and holds its stick upright, so that nothing crosses the red band. |
| `ns-space-frictionless-short/scene-2` | 526 | 49 | Tlatoāni stands on a low bench at the left, so that the cloth does not hide its tail. |
| `ns-space-friction-to-zero/scene-1` | 69 | 59 | Tlatoāni stands on a low bench behind the table. |
| `ns-space-helicity/scene-1` | 68 | 41 | Tlatoāni stands on a chest at the wall, above the rings. |
| `ns-space-same-height/scene-1` | 93 | 43 | Tlatoāni stands farther back. The prompt does not say "rain" any more. |

I did not change the briefs.

## 28 December 2026: the `ns-` scenes, group 3 (lenovinha)

**Ready for painting: 7 scenes.** With these, all 20 scenes of this host are done. I looked at each layout and each bare layout. No layer moved or shrank.

| Scene | Gap to Tlatoāni (px) | Gap to Mācron (px) | Tail | What is different |
|---|---|---|---|---|
| `ns-space-short-time/scene-1` | 89 | 53 | left | Tlatoāni stands on a chest behind the table, above the tanks. |
| `ns-space-short-time/scene-2` | 86 | 47 | left | Tlatoāni stands on a low bench behind the table. The brief says that both stand before the tank. |
| `ns-space-slow/scene-1` | 56 | 87 | left | Tlatoāni stands on a low bench behind the counter, left of the balance. |
| `ns-space-trouble-early/scene-1` | 116 | 68 | left | Mācron stands nearer to the end of the boat. The prompt does not say "rain" any more. |
| `ns-spin-grows-smooth/scene-1` | 84 | 41 | left | Tlatoāni stands farther back, and its feet are seen. |
| `ns-square-blowup/scene-1` | 43 | 79 | right | Tlatoāni is smaller and stands between the pole and the mirror. It still points at the mirror. |
| `ns-start-decides/scene-1` | 48 | 63 | left | Tlatoāni stands on a chest before the window, above the maps. The prompt does not say "rain" any more. |

I did not change the briefs.

## 28 December 2026: groups 2 and 3 of the `ns-` scenes are right (orchestrator)

**All 14 are ready to paint.** The layers are the ones reviewed before; the friends moved, and every bare layout is free of the layer.
- `ns-scaling/scene-1`: right. The marks are in the layer, so nobody has to draw them. Brief changed.
- `ns-space-continuation/scene-1`: right. The boat starts before the gate, and that is the idea: begin a little earlier. Brief changed.
- `ns-space-short-time/scene-2`: right. What matters is that nobody lifts the cloth. Brief changed.
- `ns-space-frictionless-short/scene-2`: right. The cloth in front of one foot does no harm; in the painting I will look for a third foot.
- In four scenes Tlatoāni stands high on a chest. In the paintings I will look at the chest: it must stay plain, without a drawer that looks like a sign.

## 28 December 2026: nine more `ns-` scenes rendered with the 40 pixels (host `memo`)

**Ready to paint, looked at by eye:** the full picture and the bare layout of each.

| Scene | Tlatoāni | Mācron | Tail in the picture |
|---|---|---|---|
| `ns-clay-definitions/scene-2` | 45 | 46 | left |
| `ns-comes-to-rest/scene-1`, first moment | 42 | 90 | right |
| `ns-comes-to-rest/scene-1`, later moment | 122 | 372 | right |
| `ns-energy-cancellation/scene-1` | 47 | 77 | left |
| `ns-film-backwards/scene-1` | 69 | 58 | left |
| `ns-friction-arrow/scene-1` | 58 | 87 | left |
| `ns-ladyzhenskaya/scene-1` | 60 | 60 | right, the rake is on the left |
| `ns-mirror-walls/scene-1` | 89 | 76 | left |
| `ns-periodic-uniqueness/scene-1` | 69 | 92 | left |
| `ns-periodic-uniqueness/scene-2` | 54 | 70 | left |

**Please check against the page, because more than a friend moved:**
- `ns-clay-definitions/scene-2`: the boxes are the same in the scene, but the camera sees more, so in the picture they are about 13 % smaller. Tlatoāni stood behind them and now stands at the left beside the table.
- `ns-energy-cancellation/scene-1`: no hand holds the balance now. It hangs at the same place, on a wooden post that stands on the jetty; the post is in the layer. Tlatoāni stands on the far bank. The camera is 0.2 m further left.
- `ns-periodic-uniqueness/scene-2`: no hand holds the second jar. It stood 3 cm over the table between the hands; now it stands on the table at the same place. The camera is 0.25 m further left.
- `ns-periodic-uniqueness/scene-1`: Tlatoāni stood behind the boards and now stands at the left. The boards are the same; the camera is 0.3 m further left.
- `ns-comes-to-rest/scene-1`: the two groups stand 14 cm further apart, so that the pale strip is clear. Tlatoāni stands on a low step behind the trolley, so that the gills are above the streaks.

**Only the friends moved:** `ns-film-backwards` (Tlatoāni is smaller and stands on a step that the table nearly hides), `ns-friction-arrow` (both stand farther back; Mācron is still nearest to the still bowl, asserted), `ns-ladyzhenskaya`, `ns-mirror-walls` (only the tail).

The prompts and the checks of these scenes say the same as the layouts now. A brief that still says that a friend holds the balance or the jar is older than the layout.

## 28 December 2026: the last nine `ns-` scenes are right (orchestrator)

**All nine are ready to paint**, and every bare layout is free of the layer. With them all 37 `ns-` scenes have a right layout.
- `ns-film-backwards/scene-1`: right. The lower strip has the same three pictures in the opposite order, each upside down; I compared them one by one.
- `ns-periodic-uniqueness/scene-1`: right. The boards open like a book, so the line on the paper is the groove upside down. Brief changed.
- `ns-periodic-uniqueness/scene-2` and `ns-energy-cancellation/scene-1`: right. The jar stands and the balance hangs by itself. Briefs changed.
- `ns-comes-to-rest/scene-1`: right. The white line between the halves is only in the layer. In the paintings I will look at the place under it: no friend and no tail may cross it.
- `ns-clay-definitions/scene-2`: right. Smaller boxes do no harm; the levels are still easy to compare.
- `ns-friction-arrow`, `ns-ladyzhenskaya`, `ns-mirror-walls`, scene 1 of each: right, only the friends moved.

## 28 December 2026: a repaired layout for the main picture of `ns-ladyzhenskaya` (host `memo`)

**A proposal, not a replacement.** The operator chose candidate 1 of the older layout (picture 45). Its files, its record and its script are not touched. The repaired layout is a separate item, `ns-ladyzhenskaya/hero-clean`.

- The cause: the teeth of the rake stood before the low mound and the trowel before the tall one, so the layer had notches and a bite there.
- Now nothing stands before a mound. Of the low mound 99 % is seen (the tall one hides the rest), of the tall one all (asserted). Tlatoāni with the rake keeps 42 pixels and Mācron with the trowel 40, at 1600 x 1000; what a friend holds is measured too.
- The mounds are the same. Tlatoāni is smaller and stands farther left and farther back, with the tail on the right. The camera is 0.13 m further left.
- Mācron holds the trowel beside the mound and does not pat it. If this layout is painted and chosen, the alt text must change: it says "pats the tall one".

## 28 December 2026: the repaired main picture of `ns-ladyzhenskaya` (orchestrator)

The layout `hero-clean` is right: both mounds have whole edges, and they are the same mounds. It is painted in this window as a candidate. Picture 45 stays on the page until the operator prefers another one.

## 28 December 2026: `ns-comes-to-rest/scene-1`, both glasses in the exact layer (host `memo`)

`lean-forge` found in the first paintings: the painter moves the glass by some pixels and the streaks stick out of it, the tea has two colours, and the rails turn towards the viewer.

- Both glasses with their tea are in the layer now, with the streaks in the first and a plain level surface in the second. The tea is the same colour in both. `layout-bare` has two empty places on the trolleys.
- Gaps from the whole glass and the strip, in pixels: Tlatoāni 41 and 46, Mācron 63 and 79. Seen from the camera, Tlatoāni would stand behind the second glass, so in the second half the place is 38 cm further right on the step. All else is the same in both (asserted).
- The second group stands 7 cm nearer to the strip than before.
- The prompt names no glass and no tea, says what the empty place is ("bare smooth planks"), and says that the rails run along the picture. New seeds: 2475 to 2478.
- `NO` still says "No writing, no digits, no marks, no arrows, no crown"; I did not change it, because all scenes share it.

## Painted on 28 December 2026: 43 scenes and a second main picture

All 43 scenes have a good painting, and so has `ns-ladyzhenskaya/hero-clean`. The numbers 110 to 154 wait for the choice of the operator; 154 is the picture for the CentiLEAN page. The reasons for each rejected painting are in the `record.json` of the scene.

What the paintings taught us about prompts:

- The painter paints the words that it reads. "No rain" gave rain, "no tail on the other side" gave a second tail.
- Say what an empty place is ("bare planks", "plain pale earth"), not what is missing from it.
- An empty stretch of water attracts a swimmer. Describe the surface that one sees, for example "a flat mosaic of blue glazed tiles".
- "In the finished picture each friend appears exactly once" helps against extra figures.
- Streaks, levels and other marks must be in the exact layer together with the glass that holds them. If the painter draws the glass, it moves by some pixels, and the marks stick out.

## 28 December 2026: five main pictures, group 1 (host `memo`)

**Ready to paint, looked at by eye:** the full picture and the bare layout of each, 1600 x 1000. The older pictures are not touched.

| Main picture | Tlatoāni | Mācron | In the exact layer |
|---|---|---|---|
| `ns-space-trouble-early` | 82 | 679 | the mist and the post |
| `mertens-first` | 195 | 86 | the stair, the rail, its posts |
| `mertens-third` | 122 | 69 | five jars with their seeds, five sieves, the rack |
| `polya-vinogradov` | 81 | 65 | the rope, nine arrows, the ball |
| `zeta-zeros-near-height` | 196 | 308 | the pole, all lamps, the frame |

The two numbers are the distances to the layer in pixels. The tail is on the left in all five.

**Exact, and asserted by the programs:**
- `mertens-first`: the stair climbs by (log p)/p at each prime up to 31, and the rail is log x to the same scale. The gap stays between 0.3 and 1.5.
- `mertens-third`: the levels are 1/2, 1/3, 4/15, 8/35 and 16/77 of a full jar.
- `polya-vinogradov`: the arrows are the values of a cubic character modulo 61 at 4 to 12. They come back to the ball. The rope is far too near, and the caption must say so: √61 log 61 is about 32 steps.
- `zeta-zeros-near-height`: lamp n stands where the smooth count N(t) is n - 1/2. They are mean distances, not single zeros. The window of the theorem has the height 1; the frame is larger.

**Different from the briefs, because nobody may stand in or hold a thing of the layer:**
- `mertens-first`: Mācron does not climb, and there is no cord. The posts of the rail show the gap.
- `mertens-third`: nobody pours or shakes. `polya-vinogradov`: nobody lays an arrow, and there is no dial.
- `zeta-zeros-near-height`: two clamps on the pole hold the frame. Mācron has no hook.

**Please look at:** the difference between `polya-vinogradov` and its scene-1, which has the same floor. Here one sees the whole floor from outside, with an open walk; there a closed ring of seven arrows from inside.

`ns-space-trouble-early` had this layout since 27 December, but no painting of it. New: the tail is seen, the distance from the post is measured, and the prompt says "one flat, smooth, matt slate-blue surface" for the canal.

### Review of group 1 (orchestrator, 28 December 2026)

All five are right and can be painted.

- `ns-space-trouble-early`: the mist ends at the post, and the boat is past it. The caption must say that the time before the post is not settled.
- `mertens-first`: eleven steps, at the primes from 2 to 31, as wide as the gaps between them. The gap to the rail, worked out a second time, stays between 0.35 and 1.18. The caption says "stays bounded", not "stays the same".
- `mertens-third`: 1/2, 1/3, 4/15, 8/35, 16/77. The last two levels are close (23 and 21 hundredths), as they must be.
- `polya-vinogradov`: the nine values, worked out a second time, add up to 0, and the walk ends at the ball. It does not repeat scene-1: there equal turns close a regular ring, here an irregular walk stays near its start. The caption must say that the rope is drawn far too near.
- `zeta-zeros-near-height`: three lamps in the frame, and the gaps shrink towards the top. The caption calls the lamps mean distances, not zeros.

## 28 December 2026: four main pictures, group 2 (host `memo`)

**Ready to paint, looked at by eye:** the full picture and the bare layout of each. The older pictures are not touched.

| Main picture | Tlatoāni | Mācron | Tail | In the exact layer |
|---|---|---|---|---|
| `zeta-classical-zero-free` | 107 | 118 | left | the bare strip and the flowers |
| `liouville-space` | 66 | 59 | left | seven posts with their rings |
| `smooth-extension` | 192 | 73 | left | the walk in both colours, and the line |
| `loomis-whitney` | 76 | 72 | right | three boards, three shadows, the body, the cord |

**Exact, and asserted by the programs:**
- `zeta-classical-zero-free`: the strip is c / log t wide, on the scale of the two scenes; here one sees the whole height, so one sees how slowly it gets thinner. No flower is in it. The places of the flowers are invented.
- `liouville-space`: seven rings at one height. Scene-2 has a row that runs to the horizon, so here the posts stand side by side.
- `smooth-extension`: both parts are one analytic curve with one width. The yellow walk is one way to go on, not the only one.
- `loomis-whitney`: the body of scene-1, with 8 blocks and shadows of 5, 6 and 4 squares; 64 is at most 120.

**Different from the briefs:** nobody holds a tool: no cane, shears, spirit level, float, reel, roller, lantern or charcoal. The shadows of `loomis-whitney` are straight projections, not the shadows of a lantern.

**Please look at:** the right edge of the strip in `zeta-classical-zero-free`. It is also the edge of the painted wall, so a painting whose wall moves by some pixels shows a step there.

**Briefs changed, as the review of group 1 asked:** the main pictures of `mertens-first`, `mertens-third`, `polya-vinogradov` and `zeta-zeros-near-height`.

### Review of group 2 (orchestrator, 28 December 2026)

- `liouville-space`: right, can be painted. Seven rings at one height, and the row runs across, not to the horizon as in scene-2. If the painter turns the surface into a stone floor, the prompt has to say "lake" again.
- `smooth-extension`: right, can be painted. The caption says "can be carried on smoothly", and that there are many ways to do it.
- `zeta-classical-zero-free`: the mathematics is right; the five widths follow c / log t. **Please add one thing:** a dark upright wooden post along the right edge of the wall, about 40 px wide, in the exact layer. It covers the painted edge of the wall, so a wall that moves by some pixels shows no step. It also marks the line with real part 1.
- `loomis-whitney`: 8 blocks and shadows of 5, 6 and 4 squares are right. **Please change one thing:** the body hides a third of the shadow on the back board. A reader who counts the squares finds fewer than 6. Move the body or the camera until each shadow is seen to at least 95 per cent.

## 28 December 2026: group 3 of the main pictures, and two repairs (host `memo`)

**Repaired after the review of group 2:**
- `zeta-classical-zero-free`: a dark wooden post, 40 pixels wide, stands along the right edge of the strip, in the exact layer. Gaps 107 and 75.
- `loomis-whitney`: the body hangs 1.14 m from the back board (it was 0.50 m), and the boards are deeper. All three shadows are seen whole; the program stops under 95 per cent. Gaps 102 and 70.

**Ready to paint, looked at by eye:** the full picture and the bare layout of each.

| Main picture | Friends, pixels to the layer | In the exact layer |
|---|---|---|
| `erdos-269-infinite` | Tlatoāni 164, Mācron 47 | jar with its light, crates, drops |
| `erdos-835` | Tlatoāni 106, Mācron 133 | six trays with seeds, five ribbons |
| `erdos-1084-easy-upper-d2` | Tlatoāni 183, Mācron 85 | eight pots |
| `graph` | the two Mācrons 145 and 133 | two benches, seven pots, six vines |
| `centilean` | Tlatoāni 232, Mācron 99 | board, sixteen pieces, the fog |

The tail is on the left in all of them; `graph` has no axolotl.

**Exact, and asserted by the programs:**
- `erdos-269-infinite`: P is the set of all primes. The volume of a drop is 1 over the least common multiple, and the light in the jar has the volume of all the drops together. L(5) = L(6) = 60, so the sixth crate is not larger than the fifth. The edge of the picture cuts it.
- `erdos-835`: k = 4. The sixth tray differs from each of the five in one seed, and these five have the k + 1 = 5 colours. So the picture is true as it stands; the brief had six seeds in each tray, and nothing forced the last one to stay without a ribbon. The caption should say that another choice of colours helps this tray, and then some other tray has none.
- `erdos-1084-easy-upper-d2`: all distances in the ring are exactly 1.
- `graph`: each vine goes one row down, and each pot leads to the front pot by one way. It is an example, not a part of the real map.
- `centilean`: the pieces of scene-1, without its cards. The fog is a slow change like the mist of `ns-space-trouble-early`.

**Briefs changed to match:** the main pictures of `erdos-269-infinite`, `erdos-835`, `erdos-1084-easy-upper-d2` and `graph`. The older scripts `blockout_erdos_835.py`, `blockout_erdos_1084.py` and `blockout_centilean.py` stay, because the older pictures come from them; the new ones for the first and the last end in `_hero.py`.

### Review of group 3 and of the two repairs (orchestrator, 28 December 2026)

All seven are right and can be painted. So all 14 main pictures of the list are ready.

- `zeta-classical-zero-free`: the post covers the edge and marks the line with real part 1.
- `loomis-whitney`: one can count 4, 6 and 5 squares now.
- `erdos-269-infinite`: the least common multiples 1, 2, 6, 12, 60, 60, 420 and the sum 1.78778 are right (worked out a second time). The theorem in Lean has one more term, 1, at the start; the caption does not need it.
- `erdos-835`: the last tray {0, 2, 5, 7} shares exactly three seeds with each of the five others, and these have five different colours. The changed brief with k = 4 is better than the old one, because the picture is now an instance of the theorem. The caption: "Here no colour is left for the last tray. The theorem says that this happens somewhere, however one colours."
- `erdos-1084-easy-upper-d2`: seven pots, 12 pairs that touch, and 12 is less than 21.
- `graph`: four, two, one, and the vines lead down only.
- `centilean`: the corner at the right hand of the friends is light, as it must be. The fog begins in the middle of the board.

## 28 December 2026: six briefs for a second scene, please check them (host `memo`)

In `art-inventory.json`, item `scene-2` of each theme. No layout is built yet. Each is for a step without a figure.

| Theme | Step | Idea | Checked by a program |
|---|---|---|---|
| `lights-out` | 12, why it always works | the neighbours in a quiet set, joined by cords | first set of `patterns4`: 8 lamps, 6 cords, 1 or 3 at each lamp. All 15 quiet sets of 4 by 4 have only odd numbers of neighbours and an even size |
| `peg-solitaire` | 6, the French board | rows in pairs: 12, 12, 12 against 1, 0, 0 | 36 pegs, 12 of each colour |
| `knight-tour` | 9, all boards from 5 by 5 on | three fields: 5 by 5 open, 5 by 6 and 6 by 11 closed | the parts are those of `open_rows` in `Large.lean`, 121 squares |
| `bricks` | 9, a side of its own | rods of 4, 2 and 1 in grooves of 8, 6 and 3 | the numbers of multiples of 1, 2 and 4 agree: 3, 2, 1 |
| `l-tiles` | 3, count the squares | 3 by 4 with a pot: three slabs, two bare squares | the slabs do not overlap; for no place of the pot do four fit |
| `dominoes` | 11, three holes from a path | a snake through 5 by 5, cut by the light hole | pieces of 10 and 12 squares, 5 and 6 dominoes |

**Please look at three of them with care:**
- `peg-solitaire`: the marbles have the colour of their hole, which the game does not have. The caption says so.
- `bricks`: rods in grooves are near to `bar-tiling`, which the brief of `bricks` wants to avoid. Here no board is covered.
- `dominoes`: the page says that its proof does not use paths. The picture belongs to the part “What was there before us”.

### Check of the six briefs for a second scene (orchestrator, 28 December 2026)

Read against the page texts, and the numbers worked out a second time. Five can be built, one needs another step.

- `lights-out`, step 12: right. The set is quiet for all 16 lamps; 6 cords, six niches with one and two with three.
- `peg-solitaire`, step 6: right, 12, 12 and 12 of 36. The colours of the marbles are fine with the sentence in the caption. Add to the caption that this is the French board **with the middle empty at the start**; from 16 other first holes a single marble can be reached.
- `knight-tour`, step 9: right. It is the way of the Lean proof: 5 by 5 and 5 by 6 give 5 by 11, and then 6 by 11 is joined. A cord must be readable on 121 slabs, so give the field most of the picture.
- `bricks`, step 9: right, and not too close to `bar-tiling`: there bars cover a board, here a rod is a side of the brick. Make that visible: the three edges of the brick have the three colours of the rods, and the same scale. The 4 has no choice, because only 8 is a multiple of 4.
- `l-tiles`, step 3: right. 11 leaves the remainder 2, so "at least two are left" is true.
- `dominoes`, step 11: true, but please choose step 4, "Two new rows". A large picture beside "Who proved it" would look like our proof, and the page says that our proof does not use paths. Step 4 has a figure already, but it is the main idea of the proof, so it earns a picture too.
  - Scene: two trays side by side, the same covering before and after. Left 4 by 5 with one dark and one light hole. Right 6 by 5: two new rows of paler wood in the middle.
  - Must be true, by program: each domino across the cut on the left has become two standing ones on the right, one on each side of the seam between the new rows. In every other column one new domino stands on the two new squares. All others and the holes are the same, or two rows further down. Both kinds of column occur.
  - Caption: "Two full rows come in, and the covering grows with them."

## 28 December 2026: `sat-in-np`, main picture and scene-1 (host `memo`)

**Ready to paint, looked at by eye.** The briefs are on `work/4291-satr`; the layouts are here.

| Picture | Tlatoāni | Mācron | Tail |
|---|---|---|---|
| main picture | 158 | 77 | left |
| scene-1 | 47 | 97 | right |

- `sat_shelf.py` holds the formula of the page, (x or not y) and (y or z). A picture only says which variables are true, and the program works out which tokens stand. Main picture: only z is true, and each tray has one standing token. Scene-1: only y is true, and in the front tray both tokens lie.
- Flags, posts, trays, tokens and the strip with its leaf are in the exact layer.
- **Different from the brief:** Tlatoāni does not hold the strip. It lies on the shelf before the flags, because nobody holds a thing of the layer.
- The tokens are plain violet discs. With a middle of another colour a standing token looked like an eye.

## 28 December 2026: a second scene for six puzzle pages (host `memo`)

**Ready to paint, looked at by eye:** the full picture and the bare layout of each, 1200 x 750.

| Scene-2 of | Tlatoāni | Mācron | Tail | Read or worked out by the program |
|---|---|---|---|---|
| `lights-out` | 80 | 131 | right | the set from `patterns4`; the cords follow from it: 6, with 1 or 3 at each niche |
| `peg-solitaire` | 108 | 56 | right | 12, 12 and 12, counted from the 37 holes without the middle one |
| `knight-tour` | 110 | 132 | right | the tours from `Knight/Large.lean`; 6 by 11 is joined from 6 by 5 and 6 by 6 |
| `bricks` | 87 | 54 | left | the largest side chooses first: 4 takes 8, 2 takes 6, 1 takes 3 |
| `l-tiles` | 80 | 63 | right | three slabs without an overlap, two squares left |
| `dominoes` | 75 | 59 | left | a covering found by search, and the larger one made from it as in `insert_two_rows` |

**After the check of the briefs:**
- `peg-solitaire`: the caption says which board and which first hole, and that 16 other first holes work.
- `bricks`: the three edges of the brick have the colours of the rods, at the same scale.
- `knight-tour`: the three fields fill a little more than half of the width. The two loose ends have knobs. Each field has a cord of its own colour.
- `dominoes`: new brief for step 4. Left 4 by 5 with 9 dominoes, right 6 by 5 with 14. **Three** dominoes lie across the cut, not two: with one hole on each side of the cut the number is always odd. They are golden, and the half of a domino on a new square is pale. So one sees that each golden half has got a new half. The two other columns have a whole pale domino.

**Please look at:** `dominoes`, brief and layout together, as you said; and the rows of `lights-out`, which are a little farther apart than the columns, so that one sees the upright cords.

**For the painting window:** 14 main pictures, `sat-in-np` with two, and these six are 22 sets.

### Review of SAT in NP and the six second scenes (orchestrator, 28 December 2026)

All eight are right and can be painted. With the 14 main pictures that makes 22 sets.

- `sat-in-np`, main picture: with only z true, "x or not y" holds because of "not y", and "y or z" because of z. Scene 1: with only y true, the front tray has two tokens lying flat. Both agree with the formula. That the strip lies on the shelf is better than a strip in the hand; the brief on `work/4291-satr` gets the same words before the release.
- `dominoes`, step 4: brief and layout are right. I counted 9 and 14 dominoes; the orange ones across the cut have become two each, and the holes are at (0, 2) and (3, 2), then at (0, 2) and (5, 2). My "one hole on each side" makes the number across the cut odd, as memo says.
- `bricks`: the coloured edges of the brick make the picture clear.
- `knight-tour`: the cords can be followed. The rounded colours of the exact layer are fine.

### The paintings of 28 December 2026, second window (orchestrator)

22 sets, 90 paintings. 21 places have at least one right painting, and 19 of them wait for the choice of the operator, numbers 155 to 173. The two of `sat-in-np` wait for the release of that page. The verdict for each seed stands in the `record.json` files.

- `knight-tour/scene-2` has none: the robot has a tail six times of six. Seen from so high above, it has to come from the exact layer.
- A wide bare place beside small friends attracts a third figure (`l-tiles`, `dominoes`). It helped in `dominoes` to say that the two are the only figures, and that the place down to the lower edge is one even area. "Stands far back near the wall, small" made a tiny second axolotl.
- "A smooth machine with a round back" became a wheel on the back in `graph`. Try "a smooth plain back".
- `ns-space-trouble-early`: an oar in the water is wrong here, because nobody may push the boat.
## 28 December 2026: `knight-tour/scene-2`, the robot stands behind the fields (host `memo`)

In six of six paintings the robot had a tail. Seen from high above it shows its top and its back.

- Mācron stands behind the fields now, at the upper edge, and faces the viewer. The camera is a little lower and farther back. Tlatoāni stands a little nearer.
- Fields, tours and cords are the same. Gaps: Tlatoāni 102, Mācron 61. The tail is on the right.
- The prompt names what one sees of the robot (face, light on the chest, arms, legs) and has the two sentences that helped in `dominoes`. It does not speak of its back. New seeds: 2569 to 2572.
- If the robot still gets a tail, the next step is to put it into the exact layer.

The new layout of `knight-tour/scene-2` is right: the same fields and cords, and the robot is seen from the front. It waits for the next window.

## 28 December 2026: six more briefs for a second scene, please check them (host `memo`)

Item `scene-2` of each theme in `art-inventory.json`. **No layout is built**; they wait for the operator's choice of the 64 pictures. Each is for a step without a figure, and shows what our own proof does.

| Theme | Step | Idea | Lean | Checked by a program |
|---|---|---|---|---|
| `kings` | 5, a champion is the only king | a middle post that has beaten a ring of three | `king_iff_of_champion` | with the champion one king, without it three |
| `fibonacci-nim` | 6, both together | 11 coins twice: limit 2 loses, limit 3 wins | `fibNimWinning_iff` | all games from 1 to 40 coins with every limit |
| `lattice-polygons` | 5, three and six sides | the sine as an area of 3 over an area of 5 | `sin_rat_of_edges` | arrows (2, 1) and (1, 2) |
| `anning-erdos` | 2, one quadratic equation | seven beads on a line, seven rings; one bead lies on its own ring | `quadratic` | 23r² − 86r − 145 = 0 has the solutions 5 and −29/23 |
| `conway-soldiers` | 6, a finite army is too light | two tubes of light: 1 against 0.7001 | `army_lt_one`, `not_reach` | 28 pegs, seven wide and four deep |
| `bonse` | 5, from the prime to its square | a square of 17 in a strip of 30 by 1001 | `bonse` | 2·3·5 = 30 and 7·11·13 = 1001 are both larger than 17 |

**Please look at three of them with care:**
- `anning-erdos` is the hardest picture of the six. If it is too much, step 1 could show only the two differences.
- `bonse`: for six primes Lean computes both sides; the split is used from 10 primes on. With 10 primes the sides would be 2310 and 2800733, too long for a square of 31 to be seen. The caption says so.
- `conway-soldiers`: the tubes are new in this place. The brief of the theme does not name them.

**Shared prompt text:** "a smooth plain back" instead of "a smooth machine with a round back", also in `graph`. `records.lua` has the prompts of `l-tiles/scene-2` and `dominoes/scene-2` that gave good paintings. No record is changed.

### Check of six more briefs (orchestrator, 28 December 2026)

Read against the page texts, and the numbers worked out a second time. Four are right as written, one needs a correction, one can be simpler. No layout before the operator has seen pictures 110 to 173.

- `fibonacci-nim`, step 6: **limit 4 instead of 3.** After a move the limit is twice the number taken, so it is even. With 11 coins on the table a limit of 3 never comes up in a game, and the caption speaks of a moment of a game. Limit 2 comes from 12 coins after taking 1, limit 4 from 13 coins after taking 2. The smallest part 3 lies between them, so left loses and right wins, as before. The right rake is as wide as four coins. The caption can say where the two moments come from.
- `anning-erdos`, step 2: right. The equation is 23 r² − 86 r − 145 = 0, with the solutions 5 and −29/23. Seven rings in seven colours are many: take r = 3 to 7, five rings and five beads. The bead for 5 is then in the middle. The rings for 3 and 4 pass through the pegs B and C; that is correct.
- `kings`, step 5: right.
- `lattice-polygons`, step 5: right, areas 3 and 5.
- `conway-soldiers`, step 6: right. The weight of the 28 pegs is 0.7001.
- `bonse`, step 5: right, and the caption says honestly that the proof splits like this only from 10 primes on.
- `l-tiles/scene-2`: the good painting, seed 4083, does come from the prompt in the record, with "far back near the wall, small". The same prompt gave a tiny second axolotl in 4081 and 4082. So the record stays, and for new layouts the sentence is not used.

## 28 December 2026: six second scenes are rendered (host `memo`)

Built from the checked briefs, after the operator had answered on the pictures. Not painted. All mathematics is in the exact layer, both friends stand behind it, and the robot is seen from the front. The tail is on the right in all six.

| Layout | What the program asserts | Gap to Tlatoāni / Mācron (px) | Seeds |
|---|---|---|---|
| `kings/scene-2` | six games; M has beaten all, A, B and C are a ring; kings as in `Defs/Kings.lean`: only M, and without M all three | 109 / 145 | 2573 to 2576 |
| `fibonacci-nim/scene-2` | the rule for all games from 1 to 40 coins; 8 + 3 on each side; rakes as wide as 2 and 4 coins; both moments follow a real move | 54 / 65 | 2577 to 2580 |
| `lattice-polygons/scene-2` | areas 3 and 5, sine 3/5, all corners on crossings | 47 / 74 | 2581 to 2584 |
| `anning-erdos/scene-2` | the two linear equations and 23r² − 86r − 145 = 0 with fractions; only the bead for r = 5 lies on its own ring | 132 / 79 | 2585 to 2588 |
| `conway-soldiers/scene-2` | 28 pegs, weight 0.7001; the light in the right tube has this part of the height | 45 / 61 | 2589 to 2592 |
| `bonse/scene-2` | 30 = 2·3·5, 1001 = 7·11·13; 17 by 17 pale stones; the strip leaves the picture | 48 / 74 | 2593 to 2596 |

**Please look at these points:**
- `lattice-polygons`: the square lies directly at the parallelogram, because one rod is a side of both. The boards lie under the cords, so that one can count the squares of the net.
- `anning-erdos`: the near part of the rings is outside the picture. The bead for r = 3 lies near the ring for 4, and the bead for 7 near the ring for 6; the colours tell them apart.
- `conway-soldiers`: the brightness of the tiles has the right order, but it is not to scale. With the true scale the last tiles would be dark. The tubes are to scale.
- `bonse`: all stones are the same size, but too small to be counted at a glance. The caption has to give the numbers 30 and 17.
- Left out against the briefs' theme: the rain cape in `bonse`, which cannot be seen from above.

### The check of these six against the proofs (orchestrator, 28 December 2026)

All six are right and wait for the next painting window. The numbers were worked out again by hand: the ring of three kings, 8 + 3 with the limits 2 and 4, the areas 3 and 5, 23r² − 86r − 145 = 0 with the root 5, the weight 0.700, and 17 of 30 rows.

- `conway-soldiers`: brightness in the right order is enough. The caption says that brighter means heavier, and gives no scale.
- `anning-erdos`: the caption must say that a bead belongs to the ring of its colour, and that only the red one lies on its own ring.
- `lattice-polygons`: the square may touch the parallelogram. They share a rod, and that is the point.
- `bonse`: the caption gives 30 and 17. Leaving out the rain cape is fine.
- `fibonacci-nim`: the prompt of `3da4df2e7` is the one to use.
## 28 December 2026: six new briefs for a second scene, please check them (host `memo`)

Item `scene-2` of each theme in `art-inventory.json`. **No layout is built.** Each is for a step without a figure. The numbers were worked out by a program; the texts were read against the page and not against the Lean files.

| Theme | Step | Idea | Lean names of the step | Checked by a program |
|---|---|---|---|---|
| `mathlib-sperner` | 6, one dimension lower | one side of the triangle: three doors between studs of two colours | `sperner_simplex` | all rows of 2 to 14 studs: the number of changes is odd |
| `hidden-orchard-squares` | 3, the Chinese remainder theorem | trees 1 to 24: a multiple of 10, and a multiple of 21 directly after it | `exists_hidden_square` | 20 is the first such place |
| `prime-polynomial` | 4, from two prime factors to the claim | 17 tiles in one row, 26 tiles as 2 by 13 | `composite_of_two` | n² + 1 at n = 4 and 5 |
| `reduction-to-p` | 2, carry the question over | a pile of three, turned round twice | `handoffRun` | 8 = 2 · 3 + 2 steps |
| `schur-fermat-mod-p` | 2, from triangles to sums | three pegs on a rail of 19 marks: 7 + 11 = 18, all cubes modulo 19 | `fermat_of_triangleRamsey` | the colours of 7, 11 and 18 are 0; 4³, 5³, 18³ |
| `erdos-889-v0-gt-1` | 4, just below a power of four | 4 · 4 − 1 seeds laid as 3 by 5 | `exists_two_primes_dvd_two_pow_even_sub_one` | the factors for 4² to 4⁸ have no common divisor |

**Please look at two of them with care:**
- `reduction-to-p`: one pile at three moments looks like three piles. The caption says it.
- `prime-polynomial`: tiles cannot show the sign, and the claim is about size. The caption says it.

### The check of the six briefs of `6a929d5a3` (orchestrator, 28 December 2026)

Read against the page steps and the Lean statements there, and the numbers were computed again. **All six are right and may be built.** Four need a small addition:

- `mathlib-sperner`, step 6: right as it is. In Lean the lemma is used one dimension lower on the side without the last colour; here that colour is yellow.
- `hidden-orchard-squares`, step 3: say which trees these are, because on this page a tree is a point (x, y). They are the trees of one straight line of the orchard, with y = 1 to 24. Caption: "Tree number y stands at the height y."
- `prime-polynomial`, step 4: the Lean lemma of this step starts from two different prime factors. Caption: "2 and 13 are two different primes, so 26 is such a product."
- `reduction-to-p`, step 2: put one flat arrow between the first and the second tray and one between the second and the third, in the exact layer. Then three moments are not read as three piles. The caption stays.
- `schur-fermat-mod-p`, step 2: in the example the kind is 0, so there is nothing to cancel. Caption, added: "For another kind one divides by the common factor first." The prime 19 is large enough: 17 points already give a triangle of one colour for three colours.
- `erdos-889-v0-gt-1`, step 4: right as it is. The Lean lemma is for all t from 2 on, and the picture shows t = 2.

## 28 December 2026: the second six second scenes are rendered (host `memo`)

Built from the checked briefs, with the small additions of `lean-forge` (they are in `art-inventory.json` and in the records). Not painted. The mathematics is in the exact layer, both friends stand behind it, the robot shows its front, and the tail is on the right.

| Layout | What the program asserts | Gap to Tlatoāni / Mācron (px) | Seeds |
|---|---|---|---|
| `mathlib-sperner/scene-2` | three doors, exactly on the pieces with two colours; an odd number for all rows of 2 to 14 studs | 104 / 110 | 2597 to 2600 |
| `hidden-orchard-squares/scene-2` | bands at 10, 20 and 21; 20 is the first place, the next one is 210 further | 61 / 84 | 2601 to 2604 |
| `prime-polynomial/scene-2` | 17 tiles in one row, 26 in two rows of 13; all divisors tried | 94 / 119 | 2605 to 2608 |
| `reduction-to-p/scene-2` | the piles come from moving the tokens one by one, 8 steps | 114 / 129 | 2609 to 2612 |
| `schur-fermat-mod-p/scene-2` | 7 + 11 = 18, all of kind 0 modulo 19 for the exponent 3, cubes of 4, 5 and 18 | 162 / 177 | 2613 to 2616 |
| `erdos-889-v0-gt-1/scene-2` | the same 15 seeds as 4 · 4 − 1 and as 3 · 5; twelve stay where they are | 115 / 141 | 2617 to 2620 |

**Please look at these points:**
- `prime-polynomial`: the trays lie one behind the other and not side by side, so that the tiles can be larger. The brief says so now.
- `reduction-to-p`: the two arrows are in the layer. The piles are seen from above at an angle, so the top token looks thicker than the others; all have the same height.
- `schur-fermat-mod-p`: 16 free marks are seen. The other three are under the pegs.
- `hidden-orchard-squares`: the trees have no leaves, and a cord is a broad band, so that its colour can be seen.

## 28 December 2026: the last six briefs for this window, please check them (host `memo`)

Item `scene-2` of each theme in `art-inventory.json`. **No layout is built.** With these there are 19 sets. Each is for a step without a figure of its own.

| Theme | Step | Idea | Lean | Checked by a program |
|---|---|---|---|---|
| `mertens-first` | 1, count each prime power | a board of 12 numbers and 8 prime powers with 19 pebbles | `sum_log_eq`, read | rows 6, 4, 3, 2, 1, 1, 1, 1; the product in each column |
| `loomis-whitney` | 1, the tool | 16 of 25 places for the steps 1, 2 and 2, 1 | `sq_lintegral_mul_le`, read | 16, 25, and the difference 9 |
| `np-union` | 2, one machine with two inside | a pointer to the right box, the left box is empty | `branchVerifier`, read | the branch for the hint 1, 1, 0 |
| `np-complete-fast` | 4, exactly the questions that reduce to B | six bowls with a cord to B inside a rope, two outside | `NPComplete.mem_NP_iff`, read | nothing: there is no number to check |
| `zeta-zeros-near-height` | 1, a series that reaches further left | eight golden pieces above the curve 1/√t, pushed into one frame | `term`, `norm_term_le`, read | the areas; 0.371 for eight, 0.5393 for two million |
| `bar-tiling` | 5, one definition for reading, one for proving | the same tiling as six bars and as six sets of squares | `CanTile`, `canTile_iff`, first lines read | each of 24 squares once |

**Not checked:** the proofs of these steps; I read the statements and the page texts. The value ζ(1/2) = −1.46035… is from memory; the sum of two million pieces agrees with it to three places.

**Please look at three of them with care:**
- `zeta-zeros-near-height` is the hardest one. It shows the real point s = 1/2, and the page needs complex s.
- `np-complete-fast`: two bowls outside say that some questions are not in NP. That is true, but the page does not prove it. If it is too much, the two bowls can go.
- `reduction-to-np` has no brief: its free step 3 already has the film brief with the same content.

### The check of the six layouts of `ab2805c51` and the six briefs of `d74e70787` (orchestrator, 28 December 2026)

**Layouts: all six are right** and wait for the painting window. Counted in the pictures: three doors between eight studs; 24 trees with bands at 10, 20 and 21; 17 and 2 · 13 tiles; the pile turned round twice, with both arrows; pegs at 0, 7 and 18; 15 seeds in both trays, three of them moved. The trays of `prime-polynomial` one behind the other are better than side by side.

**Briefs: all six are right and may be built.** Compared with the page steps and the Lean statements there; the numbers were computed again.

- `mertens-first`, `loomis-whitney`, `bar-tiling`: no change.
- `np-union`: no change. In `Union.lean` the bit 1 leads to the second checker, the one for B.
- `zeta-zeros-near-height`: a real s is fine for a picture, and the caption says so. ζ(1/2) + 2 = 0.5396 agrees with our own sum. **One change:** a golden piece needs no new form. Piece n lies between the heights 1/√(n+1) and 1/√n, and these ranges do not overlap. So every piece only slides sideways into the frame, at its own height, with its form unchanged. Then one sees at once that all pieces together stay below the area 1. Please assert that, and let the pieces keep their heights.
- `np-complete-fast`: keep the two bowls outside, because "and no others" is half of the claim. Caption, added: "The two bowls outside stand for questions that do not reduce to B. That there are such questions is known, but this page does not prove it."

## 28 December 2026: the last six second scenes for this window are rendered (host `memo`)

Built from the checked briefs, with the two changes of `lean-forge`. Not painted. With these there are 19 sets. Both friends stand behind the mathematics, the robot shows its front, and the tail is on the right.

| Layout | What the program asserts | Gap to Tlatoāni / Mācron (px) | Seeds |
|---|---|---|---|
| `mertens-first/scene-2` | 19 pebbles in rows of 6, 4, 3, 2, 1, 1, 1, 1; the primes in each column multiply to its number | 91 / 116 | 2621 to 2624 |
| `loomis-whitney/scene-2` | 16 of 25 places, the difference 9 | 166 / 189 | 2625 to 2628 |
| `np-union/scene-2` | the hint 1, 1, 0 leads to B and leaves 1, 0; an empty hint is rejected | 122 / 143 | 2629 to 2632 |
| `np-complete-fast/scene-2` | six bowls and B inside the rope, two outside, with the size of the bowls | 141 / 160 | 2633 to 2636 |
| `zeta-zeros-near-height/scene-2` | each golden piece moves only sideways, the heights do not overlap, the areas are 0.1716 to 0.0104 and 0.371 together | 315 / 138 | 2637 to 2640 |
| `bar-tiling/scene-2` | each of the 24 squares is covered once; bars and tiles come from one list | 131 / 156 | 2641 to 2644 |

**Please look at these points:**
- `zeta-zeros-near-height`: the boards lie flat on the terrace and do not stand on a ledge, so that both friends can stand behind them. The brief says so now.
- `loomis-whitney`: the blocks in the tray are half as high as wide, so that the empty places behind them can be seen. The brief says "flat orange block".
- The clothes are the plain cream tunic in the last twelve layouts.

### The check of the last six layouts, `a55a1e592` (orchestrator, 28 December 2026)

**All six are right.** Counted in the pictures: 19 pebbles in rows of 6, 4, 3, 2, 1, 1, 1, 1; 16 of 25 places filled, with stairs 1, 2 and 2, 1; the pointer to the right box, which holds three beads and the rest of the hint; six cords to B inside the rope and two bowls outside; eight golden pieces at their own heights in the frame; the same six bars as bars and as sets of four squares. Boards that lie flat (`zeta-zeros-near-height`) and lower blocks (`loomis-whitney`) are better than in the briefs.

19 sets wait for the next painting window.

## 28 December 2026: the 19 second scenes are painted (orchestrator, on `macuahuitl`)

32 candidates for 19 scenes, numbers 174 to 192 in `lean/art/choices.json`. The operator chooses. Seeds, reasons and the prompts that were really used are in each `record.json`; `paintedOver` says which drawing the painter got when it was not `layout-bare.webp`.

**What we learned, for the next layouts and prompts:**

- **An empty floor or lawn in front** often makes the painter enlarge the axolotl until it stands in the mathematics, or add a second one. Ten of the 19 scenes had to be painted again for this. A table, bench or counter in front usually prevents it; fibonacci-nim is the exception.
- **Where there is no table, draw a plain shape at the place of the exact things**: a cloth, a bed of earth, a slab, in one colour, without any detail. The prompt names it. This gave good paintings in six scenes of seven (anning-erdos, erdos-889-v0-gt-1, bar-tiling, prime-polynomial, hidden-orchard-squares, bonse), and not in fibonacci-nim.
- **Painting over the full layout** keeps the friends right, but the painter draws thin or small things again, a few pixels beside the exact layer. It works for large, simple things (lattice-polygons, mathlib-sperner, mertens-first). In fibonacci-nim the painting was right by itself, counted by eye, and is used without the exact layer.
- **Do not write about the feet of the axolotl.** With the words "both feet" we got loose feet at the edges of the picture; without them there were none. "Stands well behind it" is enough.
- Look for a second antenna on the robot, or two balls on one antenna. This was the most frequent small fault.

**For `memo`:** please put such a plain shape into the layout itself, and into `layout-bare.webp`, for every scene without a table.
