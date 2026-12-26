# The art pipeline: every picture of the site, made the same way

Operator's direction, 2026-12-24: the quick pictures (one prompt, FLUX.2 klein 4B) were rejected for wrong objects and a flat look.
Every picture is made with the proper pipeline, queued so that it never competes with the language models, with the same
Tlatoāni and Mācron everywhere, rich and detailed like the macron.dev reference art. Brief: `plan/art-brief.md`. Canon:
`assets/Tlatoāni + Mācron cannon guidelines.md` in <https://github.com/8007342/macron.dev>.

## The four steps

1. **Layout in Blender**, with the shared figures (`lean/art/tools/figures.py` through `blockout_classics.py`: `C.tla`, `C.mac`) and
   the shared greenhouse (`scene.py`). One function a scene; every count the picture must show is asserted. Rich set dressing:
   the painting step copies what it sees. Fermat's scenes: `lean/art/tools/blockout_fermat.py`.
2. **Paint in the studio** with `lean/art/workflows/qwen-edit-layout-hq.json`: Qwen-Image-Edit-2511 at full strength (no Lightning
   LoRA), cfg 4, RealESRGAN ×4, 3200×2000. Picture 1 is the canon picture *Understand Movement* (the richest of the three the brief
   names); picture 2 is the layout. The prompt is the manifest's shared style, setting, Tlatoāni and Mācron, and the scene's own words.
3. **Explore, then finish**: three seeds a scene at 24 steps (259 s an image), the best one again at 40 steps (421 s).
4. **Review**: contact sheets; each candidate checked against the canon's checklists (sections 45 to 47) and against the scene's
   counts; faults written down in `lean/art/<group>/candidates-hq.json`. **The operator chooses** (`lean/art/tools/choose.mjs`).

## Queued, never competing

- The studio needs the GPU and about 21.5 GiB of host RAM beside it. With Qwen4-35B-A3B loaded it is refused (`runtime_busy`).
- So paint runs only in a **GPU window**: macuahuitl-fedora unloads the language models and the embedder, and loads them again after.
  A nightly window is the operator's decision (it unloads models unattended); until then windows are opened by hand, in blocks of 2–3 h.
  **When a window ends, name the context size:** Qwen4-35B-A3B with `ctx_size` 32768. Without it the engine takes the full 262144, which leaves no room
  on the GPU: on 2026-12-26 it wrote about 1 to 4 tokens a second. Check the speed with one short question before starting a job, and run the judges with
  `JUDGE_THINK=0`, as for the first set.
- In a window, **one ticket at a time**: a ticket sent while another runs is refused at admission and not retried (measured 2026-12-24).
- `lua scripts/art_batch.lua prepare <manifest>` renders the layouts and stages the inputs; it writes the jobs, the exact arguments of
  `studio.queue_workflow`. `lua scripts/art_batch.lua collect <manifest> <done.tsv>` keeps the renders as WebP with full provenance.

## Measured (2026-12-24, test window)

| Setting | Seconds an image | Note |
|---|---|---|
| 40 steps, cfg 4, full model | 421 | the reference quality |
| 24 steps, cfg 4, full model | 259 | nearly as good; less detail in the background |
| FLUX.2 klein 4B, one prompt, no layout | 7–14 | rejected: wrong objects, flat |

Faults of the first test, fixed in the shared figure: smooth paddle gills (now a feathery fringe, canon 5) and a kimono collar (the
prompts now ask for the canon's straight tunic with a stepped teal border, and refuse "kimono, wrap collar").

## The first batch (2026-12-24, one window of 2 h 10 min)

- 18 explore renders (257 s each) and 6 finals (423 s each), on cuda, no failures, one ticket at a time; a tray restart on the host
  in the middle cost nothing. Count 3 with consecutive seeds made one ticket per scene.
- **The 40-step final is not always better.** Two of six finals grew faults their 24-step versions of the same seed did not have:
  a robot antenna on Tlatoāni (judges), and a two-headed Mācron and cyan eyes on Tlatoāni (observations). So every final is
  reviewed against its explore render, and the better one is offered. Reviews: `lean/art/fermat-margin/candidates-hq.json`.
- Recommended to the operator: overview 1638-40, library 1639-40, checker 1638-40, descent 1637-40, judges 1638-24,
  observations 1638-24. None is chosen until the operator chooses.

## Window 1 of the site (2026-12-24)

- 15 explore renders and 2 finals. Good: erdos-889 (the pond) and the warm-up path. Not better than the current pictures:
  erdos-1084 and erdos-835. Their old block-out scripts build an empty grey room with the old figures, and the painter copies
  the emptiness (flat, over-yellow walls). **The layout's set dressing decides the richness.** Port both scenes to the shared
  greenhouse (`C.start()`) before the next try. erdos-269: beautiful, but the drops grow with the crates; its exact drops
  need `finish.mjs` again, as for the current picture.
- A parchment-like border appeared in the outdoor scenes; later windows refuse "picture frame, border, torn paper edge".
- The batch generator once deleted an old exclusion ("No axolotl, no table, no text." went because it mentioned text) and
  added both characters to every scene. Fixed: old exclusions stay, and a character is described only where it appears.

## Window 2 of the site (2026-12-24)

- 15 explore renders and 3 finals. **An indoor scene must name its setting in the prompt**: zeta and Mertens 3, painted
  without it, got a flat parchment-yellow background; home, review and findings, painted with "Setting: a cosy greenhouse ...",
  came out as rich as the Fermat pictures. The generator now adds the setting to every scene that `start()` puts in the
  greenhouse; zeta and Mertens 3 wait in `retry-2.json`.
- `art_batch.lua prepare` refuses any scene that does not use `{setting}` or a sentence starting `Setting:`; the error names
  the scene, before it stages files or starts a layout render.
- The 40-step final was worse again once: review grew loose paper on the bench, so its 24-step render is recommended.
- Recommended: home 1637-40 (tower counted 2, 4, 5, 3, 3), review 1637-24, findings 1638-40.
- `art_batch.lua collect` now records a final that was not staged, from the manifest; `wait` records a ticket's renders.

## The plan

1. **Fermat's margin**: 6 scenes, `lean/art/batch/fermat-margin.json`, 18 explore jobs (78 min), then 6 finals (42 min).
2. **Every existing picture of the site** (about 30, `lean/art/pictures.json`): layouts again from their block-out scripts with the
   new figures, the same counts and the same scene words from `lean/art/candidates.json`, painted the same way. About 6.5 h of
   exploring and 3.5 h of finals, in several windows.
3. After each batch: review, a contact sheet for the operator, and only then `choose.mjs` and the page build.

## Rejected

The ten FLUX.2 klein candidates of `lean/art/fermat-margin/` (commit fc7d644) were rejected by the operator on 2026-12-24 and removed.
