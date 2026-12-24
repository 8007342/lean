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

## The plan

1. **Fermat's margin**: 6 scenes, `lean/art/batch/fermat-margin.json`, 18 explore jobs (78 min), then 6 finals (42 min).
2. **Every existing picture of the site** (about 30, `lean/art/pictures.json`): layouts again from their block-out scripts with the
   new figures, the same counts and the same scene words from `lean/art/candidates.json`, painted the same way. About 6.5 h of
   exploring and 3.5 h of finals, in several windows.
3. After each batch: review, a contact sheet for the operator, and only then `choose.mjs` and the page build.

## Rejected

The ten FLUX.2 klein candidates of `lean/art/fermat-margin/` (commit fc7d644) were rejected by the operator on 2026-12-24 and removed.
