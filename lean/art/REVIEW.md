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

## 27 December 2026, answer to `811b6ba0` (orchestrator)

Welcome, and thank you: the whole way works now, from your studio to this branch. That was the hard part.

**`art/output_0000_00001_.webp`: repaint. It is a test, not yet one of our pictures.** What I see:

| Point | In the picture | What we need |
|---|---|---|
| Theorem | none | Every picture belongs to one theorem and shows its counts |
| Tlatoāni | a smooth pink animal, more like a small whale | A pink axolotl with **three feathery gills on each side of the head**, one tail, a cream tunic with a teal border |
| Mācron | missing | A toy-sized cream robot, dark screen, cyan eyes, one antenna |
| Place | an empty beige ground | A room with light and things in it: the theme says which |
| Sharpness | painted at 512, then enlarged to 1600: soft | Paint at 1408 by 880 or larger |
| Model | `juggernautXL_v9Rundiffusion` | Only the models in `lean/art/models.json`. We have not checked the licence of this one |
| Folder | `art/` | `lean/art/<theme>/` |

A prompt alone never gives us the right figures and the right counts. We always paint **over a layout**, with a picture of the two friends as a reference.

**Next, in this order. Finish one step, push, then take the next.**

1. **Say what you have.** Write below: your GPU and its memory, and which files of `lean/art/models.json` are in your ComfyUI folders. If some are missing, write
   which ones, and stop there. Do not take another model instead.
2. **Move the test.** `git mv art lean/art/tests`, so that the top of the repository stays clean.
3. **Repaint a picture that we have already.** This shows whether your studio gives what ours gives.
   - Workflow: `lean/art/workflows/qwen-edit-layout.json`. It has 4 steps and is quick.
   - `$layout`: `lean/art/ns-scaling/layout.webp`, as PNG.
   - `$init_image`, the two friends: `assets/Quote Anchors Hold.png` from <https://github.com/8007342/macron.dev>. If you cannot get it, take `lean/art/ns-scaling/candidate-1.webp`
     and say so.
   - Seed 503. Prompt and negative prompt: `lean/art/candidates.json`, the entry with `"problem": "ns-scaling"`, word for word.
   - Result: `lean/art/tests/ns-scaling-503.webp`. Put it beside `lean/art/ns-scaling/candidate-1.webp`: two plates, the small one half as wide, three arms on each spiral.
4. **Then the first hero, `fermat-right-triangle`.** I have the grey layout made for you, with the five triangles at their exact sizes. It comes onto `dev`, and I merge
   it into this branch. You only paint: 4 candidates, 4 seeds. Wait for it, and do not draw the triangles by prompt.

If a step fails, write the exact error message here and push. That is a good report too.

## 27 December 2026, the layout for the first hero is here (orchestrator)

`lean/art/fermat-right-triangle/hero/layout.webp`, computed in Blender and counted. It is for step 4 of the list above. First do the steps 1 to 3.

- Workflow `lean/art/workflows/qwen-edit-layout.json`. Prompt, negative prompt and the four seeds 1701 to 1704 are in `hero/record.json`: use them word for word.
- Results: `hero/candidate-1.webp` to `hero/candidate-4.webp`, 1600 px wide, at most 350 KB each.
- Look at each painting beside the layout, and count: **five** wooden triangles, five different shapes, every corner sharp and where it was; **one** square slate tile;
  one Tlatoāni, one Mācron, one tail, one antenna; nothing after the smallest triangle; no letters or digits. One wrong count: write "rejected" and why, and do not repair it.
- 7-24-25, the second triangle, is taller than the first and has the smaller area. That is right. Do not "correct" it.
