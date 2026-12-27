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
