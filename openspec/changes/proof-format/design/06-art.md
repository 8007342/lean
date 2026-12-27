# 6. Art and animation

Counts and every single picture: `data/art-inventory.json`. The pipeline that exists: `plan/art-pipeline.md`. This file adds what the
Proof Format needs and changes nothing in that plan without saying so.

## 6.1 Four ways to show something, and when each is right

| | Small graph (SVG, drawn by the build) | Stepped picture (`motion`) | Rendered art (`hero`, `scene`, `station`) | Rendered loop (`loop`) |
|---|---|---|---|---|
| Made by | `scripts/pictures/` | the same, several frames | Blender block-out, then ComfyUI | Blender animation, then ComfyUI video |
| Says | The exact thing, with numbers | How the thing changes as one number changes | What it is like; where we are | A movement that words and stills cannot give |
| Can be wrong about the mathematics | No: computed and tested | No | Yes: so it has "must be true" | Yes |
| Text and digits inside | Yes | Yes | **Never** | **Never** |
| Cost | Seconds of CPU | Seconds of CPU | Minutes of GPU and a person's choice | About 15 minutes of GPU and CPU, and a person's choice |
| Use it for | Every step | Every claim; any "watch it grow, shrink, settle" | The top of a page; one or two turning points of a proof | Only the 12 ideas of 6.6 |

**The rule of choice.** If the idea has a number, draw it. If the number changes, step it. Rendered art never carries the argument: a
reader who sees no rendered picture must lose nothing of the proof. Art is for arriving, for remembering which proof this is, and for
the one moment in a proof where a picture from life makes the idea land.

## 6.2 The kinds of rendered art

| Kind | Where | Painted size | Shipped | Budget for each file | Count on a page |
|---|---|---|---|---|---|
| `hero` | Top of a theorem page, a chapter, a landmark | 3200 × 2000 | WebP 1600 × 1000 and 800 × 500 | 250 KB and 90 KB | exactly 1 |
| `scene` | Inside a step named in the inventory | 2400 × 1500 | WebP 1200 × 750 and 600 × 375 | 180 KB and 60 KB | 1 to 3 on a theorem page, at most 1 in a step |
| `station` | The card of a chapter on `/learn/` and the top of the chapter | 3200 × 2000 | WebP 1600 × 1000 and 800 × 500 | 250 KB and 90 KB | 1 for each chapter |
| `loop` | Inside a step named in the inventory | 640 × 400, 12 pictures a second | WebM (VP9 or AV1) and MP4 (H.264), a poster in WebP, 3 key frames in WebP | 900 KB for each video, 60 KB poster | at most 1 on a page |

- **Light and dark.** One painting serves both. It keeps its own colours and sits on a frame in the page's `--card` colour with a thin
  border. Paintings avoid large areas of pure white and of pure black, so that neither theme is glared at. No second, dark painting is made.
- **Loading.** The hero has `width` and `height`, `fetchpriority="high"` and no lazy loading. Every other picture is `loading="lazy"
  decoding="async"` with `width` and `height`, so nothing jumps.
- **Alt text** says what the picture shows, in at most 30 words, and after it the caption says what it stands for. A picture that only
  repeats its caption has `alt=""`.

## 6.3 The pipeline for one picture

```
theme (inventory) ─▶ block-out in Blender (CPU) ─▶ paint in ComfyUI (GPU window) ─▶ candidates
      ─▶ checks by machine ─▶ contact sheet ─▶ THE OPERATOR CHOOSES ─▶ finish (CPU) ─▶ shipped files + provenance
```

1. **Brief.** The item in the inventory: scene, purpose, must be true; with the theme: place, light, outfit, tools. The implementer
   writes no scene that is not in the inventory. A new scene is first a row there.
2. **Block-out (Blender, CPU).** One Python file for each picture, `lean/art/tools/blockout_<theme>_<item>.py`, from the shared
   `scene.py` and `figures.py`. It places the two figures, the objects **in the exact numbers of "must be true"**, the camera and the
   light. It writes a grey render, a depth picture and a line picture. A person can already check the counts here, before any GPU time.
3. **Paint (ComfyUI, in the GPU window only).** `lean/art/workflows/qwen-edit-layout-hq.json`: the block-out as layout, the two identity
   sheets as references, the prompt built from the theme by a script (so that outfit and place are the same words in every picture of
   a theme). Four candidates for a hero, three for a scene, with different seeds. Prepared and collected with `scripts/art_batch.lua`.
4. **Checks by machine**, before a person looks: size and file type; no text (the text finder of the studio, where there is one, else a
   person); the figures' count (two, and Mācrons at most five where the inventory asks for several); mean brightness between 25 % and
   80 %; a hash, to refuse a copy of another picture.
5. **Checks by a person**, with the canon's lists (sections 45 to 47 of the guidelines in macron.dev) and "must be true": every count
   and every relation that the row names, counted on the picture. One wrong count rejects the candidate. This cannot be left to a model.
6. **The operator chooses**, on the page that `lean/art/tools/choose.mjs` makes. The choice is written to `lean/art/pictures.json`.
   No picture is on the site without a line there. An agent never chooses.
7. **Finish (CPU).** Scale, sharpen lightly, export the sizes of 6.2 as WebP. Nothing is repainted here.
8. **Provenance**, in `lean/art/pictures.json` for each chosen picture: theme and item, workflow file and its hash, model names and
   licences (from `lean/art/models.json`), seed, steps, the block-out file, date, "chosen by the operator". The page shows under each
   picture a fold "About this picture": made with local models, the licence, and "a picture for the idea, not a proof".

**Rules that hold for every picture** (from the operator's order and `plan/art-brief.md`): local models only, with licences that allow
publishing; no text, digits, letters, signs of mathematics or logos inside; arrows only as plain shapes; the two friends as in the
canon (6.5); no real person, no real place that can be recognised; nothing sad, frightening or mocking.

## 6.4 "Must be true"

A picture of mathematics can lie. Every row in the inventory therefore has `mustBeTrue`, written before the picture is made:

- **Counts**: "seven stones, the third and the fifth glow". Counts above 12 are not asked of a painting: use "many" and a graph.
- **Order and size**: "each step is lower than the one before", "the right bar is clearly the longer".
- **What must not be suggested**: "the path does not end inside the picture" (there is no largest prime); "no jar after the sand has run
  out" (the theorem is silent there); "they are not at the landmark".
- **An honest metaphor says where it stops.** Example, helicity: linked rings show where the idea comes from. For a smooth flow the
  helicity is an integral over the box, any real number, not a count of links. So the linked rings are a `scene` in the step that
  tells the origin, the caption says the limit of the picture, and the hero shows the corkscrew and its mirror image instead.
- A caption never says more than the theorem. For flows it follows `scripts/claims.test.mjs`.
- Where no honest picture from life exists, the row says so and the page has a graph only. A missing picture is better than a false one.

## 6.5 The two friends, and the Blender models

- **Canon**: the guidelines of the macron.dev repository, file `assets/Tlatoāni + Mācron cannon guidelines.md` (read at its commit
  `b1a41ce` of 2026-12-22). Tlatoāni: a pink axolotl, one tail, gills, no moustache, cream tunic with teal accents. Mācron: a
  toy-sized cream robot, a dark screen with cyan eyes, one antenna with an orb, a right arm that takes attachments. At most three to
  five Mācrons in one picture. The theme adds **one accessory and one tool** for Tlatoāni and **one arm attachment** for Mācron, and nothing else changes.
- **What was found, exactly.** The macron.dev repository holds **no `.blend`, `.glb` or `.fbx` file**. Its "Blender models" are Python
  programs that build the figures: `art/tools/blockout.py`, `blockout_canon.py`, `blockout_room.py`, with the helpers `loop_blend.py`,
  `pack_control.py`, `pack_bridge.py`, `pin_ends.py`, `breakdown.py`, and three recipes under `art/animations/`
  (`greenhouse-loop`, `ink-dot-loop`, `learning-animations`, schema `macron.dev/animation-recipe/v2`). This repository has its own
  figures in `lean/art/tools/figures.py`, which calls them "working models, not canon".
- **Open input for the implementer (decision D6):** if sculpted models of the two exist somewhere else, the operator must say where.
  Until then the block-outs use `lean/art/tools/figures.py`, and identity comes from the two reference sheets, as today. Do not invent a path.
- **Animation workflows** (`wan-vace-loop.json`, `wan-vace-canon.json`, `wan-vace-room.json`, `assemble-webp.json`) exist only in
  macron.dev. `lean/art/workflows/` has none. They must be copied with their provenance before the first loop (decision D7), and the
  video model must be added to `lean/art/models.json` with its licence (Wan 2.2 Fun VACE 14B is stated there as Apache-2.0: check the
  licence file of the model itself before publishing).

## 6.6 Animations

**Three sorts of motion, from cheap to dear:**

| Sort | What | When |
|---|---|---|
| **Stepped picture** (`motion`) | 3 to 6 frames of a graph. The reader presses "n = 7", or Back and Next. It never moves by itself | Whenever one number changes and the picture with it. One for every claim |
| **Small CSS or SVG animation** | A line that draws itself, a dot that walks, in at most 2 seconds, once, after a press | Only inside a stepped picture, between two frames, to show which thing moved |
| **Rendered loop** (`loop`) | The two friends doing the thing, 4 to 8 seconds | Only where the idea is a movement in time or space |

**Which ideas need a rendered loop.** The inventory names 12, one for a theme at most:

| Theme (item) | What the movement shows |
|---|---|
| example-exists-prime-ge (`loop`) | ∀ then ∃ as a game of two players: first the challenge, then the answer. |
| ns-square-blowup (`loop`) | Feel the speed-up that a still picture cannot show. |
| mertens-third (`loop`) | The sieve as a process: each prime removes a share of what the earlier ones left. |
| polya-vinogradov (`loop`) | See the walk stay inside while it grows. |
| ns-scaling (`loop`) | Zoom in and speed up time together. |
| ns-energy-cancellation (`loop`) | Shape changes, total does not. |
| ns-plane-global (`loop`) | Friction takes the smallest waves first. |
| ns-space-spin (`loop`) | At each moment take the highest spin: that is the function b(t) of the theorem. |
| mathlib-sperner (`loop`) | The door walk: you cannot be trapped, so you arrive. |
| p-in-np (`loop`) | The certificate is empty: nothing in it was used. |
| fermat-right-triangle (`loop`) | The descent: each step gives a strictly smaller whole number, and that cannot go on. |
| journey (`kernel-loop`) | What the Lean kernel does: a small, strict test that every step must pass. It does not judge whether the tower is the one you wanted. |

**Rules for every animation** (the spec makes them testable):

- **Nothing moves by itself.** A loop shows its poster and a button "Play (6 seconds, no sound)". It plays when pressed, and stops when
  pressed again or when it leaves the screen. A loop that plays repeats at most three times and then shows its poster again.
  This is stricter than WCAG 2.2, 2.2.2 (Pause, Stop, Hide), which asks for a way to pause what starts by itself and lasts more than
  five seconds: here nothing starts by itself.
- **`prefers-reduced-motion: reduce`**: no button to play in place. The three key frames are shown side by side with their sentences,
  and a link "Play the animation anyway". CSS transitions are off.
- **Length** 4 to 8 seconds; **loop** closed (the last picture meets the first); **no sound track**; **no flash**: no change of more
  than 10 % of the picture's brightness between two pictures, which keeps it far inside WCAG 2.3.1 (three flashes).
- **Poster**: the frame that shows the idea best, not the first. `preload="none"`. The video is fetched only on the press.
- **Captions**: a loop has no speech. It has a visible sentence under it that says what happens, and a longer description in a fold
  "What the animation shows", which is also what a screen reader and the print get, with the three key frames.
- **Format**: `<video muted playsinline preload="none" poster>` with WebM and MP4. Not animated WebP: it cannot be paused, and it is
  larger (measured in macron.dev: 1.2 MB at 640 × 480 for 4 seconds). **Size**: 900 KB for each file.
- **The same theme**: the first picture of a loop is painted from the theme's identity like a still, and the place, outfit and tools are those of the theme.

**Making a loop** (measured in macron.dev for 48 pictures at 12 a second, 640 × 480): Blender animates the block-out and renders a depth
video on the CPU (about 5.5 minutes); ComfyUI makes the clip from the depth video and one identity picture with a local video model
(about 10 minutes of GPU); the ends are joined (`loop_blend.py`, `pin_ends.py`); a person checks every "must be true" on at least the
three key frames; the operator chooses; an encoder writes WebM and MP4. **Open input (decision D8):** the encoder. `ffmpeg` could not
be installed in the forge where this was designed. The implementer must say which encoder the forge has before phase 5 begins.

## 6.7 GPU time and the order of work

- GPU work runs only in the GPU window, one ticket at a time, through the queue (`plan/art-pipeline.md`). Everything else
  (block-outs, checks, finishing, pages) runs outside it and in parallel.
- Estimate from the measured times (40 steps, about 7 minutes a candidate): 32 heroes × 4 + 61 scenes × 3 + 8 stations × 3 = 335
  candidates, about 39 hours of GPU; 2 remakes, about 1 hour; 12 loops with 2 tries each, about 4 hours. Together about 44 hours of GPU
  windows, and 103 choices for the operator, in batches of one family.
- The operator approved art "one window at a time" alternating with proofs. The plan in `tasks.md` keeps to that: one family for each window.
