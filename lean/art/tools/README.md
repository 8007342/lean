# Art tools: Blender block-outs and reusable figures

The pictures for the proofs are made in two steps, the way macron.dev makes its art:

1. **Block-out in Blender** (the `bpy` 5.3 wheel, Python 3.13, headless). A scene script builds the
   picture in 3D, with every count the mathematics needs computed and asserted, and renders a
   colour (clay) pass and a depth pass.
2. **Paint in the forge's ComfyUI studio** (`studio.run_workflow`) with a workflow from
   `lean/art/workflows/`. ControlNet depth and canny from the block-out keep the geometry and the
   counts; IP-Adapter takes the look from a macron.dev canon picture.

## Files

- `figures.py`: Tlatoāni and Mācron as posable Blender figures built to the canon. Import it from
  any scene, place a figure with `loc`, `height` and `facing`, pose it with `pose={...}`, or rotate
  its named joints (`<prefix>-head`, `-arm_r`, `-hand_l`, `-tail0`, ...) and keyframe them for
  animation. `<prefix>-hand_r` / `-hand_l` are where a scene parents a held prop.
- `turnaround.py`: renders both figures from four sides; run it after every change to `figures.py`.
- `need_gpu.py`: stops every render program at once, with a clear message, when Blender finds no graphics card. Pictures and films are never
  rendered on the CPU. `scene.py` and `turnaround.py` import it, and every other render program imports `scene.py`.
- `scene.py`: the shared parts of every block-out: greenhouse, bench, pots, camera, the middle-60 % check, and the clay and depth passes (1600x1000, lossless).
- `blockout_erdos_1084.py`, `blockout_erdos_835.py`, `blockout_centilean.py`: one scene each; every count the mathematics needs is asserted.
- `blockout_classics.py`: the scenes of the classical theorems, the Navier–Stokes pages and the pages `home`, `review`,
  `findings` and `graph`, one function each, with the counts asserted. `blender-python lean/art/tools/blockout_classics.py
  <folder> <scene ...>` renders the colour pass, which `lean/art/workflows/qwen-edit-layout.json` paints. The layout of each
  chosen picture is `lean/art/<problem>/layout.webp`; the prompts and seeds are in `lean/art/candidates.json`.
- `blockout_fermat_right_triangle.py`: the hero of `fermat-right-triangle`: five right triangles and one tile at one scale. It measures the meshes,
  checks with rays that every corner is seen, and writes `counts.json`. Words, seeds and counts: `lean/art/fermat-right-triangle/hero/record.json`.
- `blockout_schur_fermat.py` and `blockout_sperner.py`: the heroes of `schur-fermat-mod-p` (11 marks, three pegs, one thread) and `mathlib-sperner`
  (the mosaic of `mathlib-sperner/layout.json`). They use `exact.py`, which counts each thing on the render and writes the exact layers: `-bare.png` to
  paint from, `-overlay.png` to lay over the painting, and `-mask.png`. How to use them: `overlay` in `lean/art/<theme>/hero/record.json`.
- `blockout_bar_tiling.py`: the hero of `bar-tiling`: 36 stones in four shades, eight bars that leave no place for a ninth, and a tally frame
  with a bead for each stone. It uses `exact.py` too. `--draft` renders the grey picture only, without the counting.
- `courtyard.py`: the courtyard for boards on the ground: ground with a hole, wall, plants, well, snow, flat tiles with any outline, clothes for
  Tlatoāni, and `reach`, which turns an arm until the hand is at a point.
- `blockout_knight_tour.py`: the hero of `knight-tour`. The tour is read from lean/LeanBoard/Knight/Tour.lean.
- `blockout_l_tiles.py`: the hero of `l-tiles`. The 21 slabs are compared with lean/figures/l-tiles-eight.html.
- `blockout_conway_soldiers.py`: the hero of `conway-soldiers`. It plays the 19 moves of the Lean file, so the position is a real one.
- `blockout_peg_solitaire.py`: the hero of `peg-solitaire`: 33 hollows and 32 marbles, one of them in the air.
- `blockout_lights_out.py`: the hero of `lights-out`: 25 niches, and the five lamps that one press turns on.
- `blockout_fibonacci_nim.py`, `blockout_kings.py`, `blockout_bricks.py`, `blockout_dominoes.py`: the heroes of these themes. The league and the
  covering are read from the published drawings; the split of 12, the kings and the filling of the chest are computed.
- `blockout_hidden_orchard_squares.py`, `blockout_lattice_polygons.py`, `blockout_anning_erdos.py`: the heroes of these themes. The orchard is to
  scale: 315 trees, and the program finds the hidden square itself.
- `hero.py`: what the newer heroes have in common: the camera, the draft, the exact layers and the limits. `postroom.py`: the post room, with desks,
  pigeonholes, an envelope and a window.
- `blockout_bonse.py`, `blockout_prime_polynomial.py`, `blockout_zeta_zero_free_region.py`, `blockout_mertens_second.py`: the heroes on the hill and at the bed.
  The piles of `bonse` have logarithms as heights, and the zigzag of `mertens-second` climbs by 1/p.
- `blockout_p_in_np.py`, `blockout_np_union.py`, `blockout_reduction_to_p.py`, `blockout_reduction_to_np.py`: the heroes in the post room.
- `blockout_journey.py`, `blockout_millennium.py`: the heroes of these two pages.
- `blockout_<theme>_scene_<n>.py`: the smaller pictures inside a proof, 1200 by 750 pixels. They are built like the heroes and go to `lean/art/<theme>/scene-<n>/`.
- `film.py`, `film_<theme>.py`, `film_encode.py`, `film.js`: the films. The steps and the rules are in `lean/art/FILMS.md`.
- `pot_bench.py`: the bench, the slices and the pots of `erdos-1084-easy-upper-d2`. `seed_trays.py`: the trays of `erdos-835`, with a real Steiner system of 14 trays.
- `packing_table.py`: the numbers of `erdos-269-infinite` for the set of all primes.
- `garden_wall.py`: the wall of `zeta-classical-zero-free` with its bare strip, for scenes.
- `stations.py`: the eight stations of `journey`; `blockout_journey_station_<n>.py` calls it.
- `blockout_fermat.py`: the six scenes of the workbench Fermat's margin, with richer set dressing. Since 2026-12-24 every picture
  is painted by `lean/art/workflows/qwen-edit-layout-hq.json` (full model, 24 or 40 steps, RealESRGAN ×4) in a GPU window, through
  `lua scripts/art_batch.lua` and a manifest in `lean/art/batch/`: see `plan/art-pipeline.md`.
- Tlatoāni's gills in `blockout_classics.py` carry a feathery fringe (canon section 5) since 2026-12-24; layouts made before
  have plain leaf-shaped gills.


## Status of the figures: working models, not canon

`figures.py` is a working model. The operator has not approved it, and it is not canon. Its proportions
and colours were taken from these macron.dev pictures, which the art brief names as the style to match:
`assets/Quote Anchors Hold.png`, `assets/Ranitas Quiet Pond.png` and `assets/Understand Movement.png`,
read with the canon (`assets/Tlatoāni + Mācron cannon guidelines.md`, sections 3 to 8 for Tlatoāni and
15 to 22 for Mācron). Where the figures and a canon picture disagree, the picture wins: fix the figure.

## Running

In a forge:

    uv python install 3.13
    uv venv --python 3.13 ~/.cache/tillandsias-project/bpy/venv
    uv pip install --python ~/.cache/tillandsias-project/bpy/venv/bin/python bpy==5.3.0
    ~/.cache/tillandsias-project/bpy/venv/bin/python -I lean/art/tools/turnaround.py /work/tmp/imagegen/figs
    ~/.cache/tillandsias-project/bpy/venv/bin/python -I lean/art/tools/blockout_erdos_1084.py /work/tmp/imagegen/pots

Then call `studio.run_workflow` with the request saved beside the picture (`<problem>/recipe/studio-request.json`).
Each picture's `art.json` records the models, licences, seeds and the faults seen.
