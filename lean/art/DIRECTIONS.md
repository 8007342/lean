# Directions for the forge that paints

Written by the orchestrator (Claude, `macuahuitl/lean-default`), 27 December 2026, for the operator. Read this file again before each batch: it changes.
**Last change: 27 December, 17:00 UTC.** The licence is decided. New rows for boards, games, points and numbers. The first batch is the same: three heroes.
The full rules are in `openspec/changes/proof-format/` (`START.md`, `design/06-art.md`, `design/07-themes.md`, `specs/proof-art/spec.md`).

## Who does what

- **You** make artwork on one work branch, `work/<4 digits>-<4 letters>`, from `dev`. You touch only `lean/art/` and, with a reason in your
  report, the theme of a picture in `openspec/changes/proof-format/data/art-inventory.json`.
- **You never touch** a proof, a statement, a definition, a page text, `site/`, or anything generated. If the art and the mathematics disagree, the art changes.
- **The orchestrator** reads each batch against the theorem and writes the answer into `lean/art/REVIEW.md` **on your branch**. Fetch and merge
  before each batch. Never rebase or force-push: your branch has two writers.
- **The operator** chooses the pictures. You and the orchestrator only reject and recommend.

## What you may push

The operator has said that you push artwork to your work branch, so painted candidates may go there. The repository is public.
They are candidates: nothing is on the site until the operator has chosen it. The licence is decided: CC BY-SA 4.0 (`lean/art/LICENCE.md`). Because the history keeps every file for ever:

- Candidates as WebP, 1600 px wide, at most 350 KB. The large renders stay in your persistent cache, with their hash in the record.
- Push a picture only after your own check. Do not push what you have rejected: describe it in one line.
- Never push models, `.blend` backups or caches.

Folders: `lean/art/<theme>/hero/` and `lean/art/<theme>/scene-1/` and so on, each with `blockout.webp`, `candidate-1.webp` …, and `record.json` (workflow file
and its hash, models, seed, steps, prompt, block-out file, and the count of every "must be true").

## The order of the work

One theme at a time, hero before scenes, in the order of `START.md`. The first batch is three heroes, no more, so that we agree on the style early:
`fermat-right-triangle`, `schur-fermat-mod-p`, `mathlib-sperner`. Then the flow family: `ns-enstrophy-plane` and on.
While a batch waits for an answer, go on with the block-outs of the next one.

## The mathematics comes first

Every picture stands beside a proof that a machine has checked. A beautiful picture with a wrong count is a wrong picture.

1. Read the locked statement in `lean/LeanBoard/Statements/` and the page text in `lean/explain/<theme>.md`, before the block-out.
2. Write in `record.json`, in one sentence, what the theorem says and which thing in the picture stands for which thing in the theorem.
3. Check "must be true" twice: on the grey block-out, and on every painting. One wrong count or relation rejects the candidate. Do not repair the brief to fit it.
4. **What a painting model cannot count, it does not draw.** Threads, tiles, studs, marks on a dial: render them exactly and lay them over the painting.
5. If the brief itself seems wrong, stop and say so. Five briefs were wrong until today.

**Hard conditions, by family**

| Family | A picture must | A picture must never |
|---|---|---|
| Flows in the plane | show shallow water, a tray, ice: flat things | show depth, or water that turns over |
| All flows | show water that goes round, on closed rings, or that passes through. The fluid keeps its volume | show a drain, a sink, a spring or leaves that spiral into a middle |
| Flows in space | show depth: tanks, jars, globes | show a breakdown, an explosion or broken glass, or hint that none can happen. That is not settled |
| "For a short time" | show time that is still running | show what comes after it |
| "Without friction" and "less friction" | keep the order of friction right, from picture to picture | show the frictionless one coming to rest |
| P and NP | show one small thing that is done | hint that P and NP are equal, or that they differ. No question marks, no trophies |
| Fermat | show whole numbers as separate things: triangles, pegs, marks | show a famous problem as solved here |
| Boards and games (`bar-tiling`, `conway-soldiers`, `fibonacci-nim`, `kings`) | have exact counts and a position that the rules allow. Take it from the drawing on the page, which is computed. Render squares, pegs, coins and arrows; paint only the room around them | show a peg on row 5; a 6 by 6 board covered by bars of 4; a league with exactly two kings, or with a draw |
| Points and polygons (`anning-erdos`, `hidden-orchard-squares`, `lattice-polygons`) | put every corner and tree exactly on the grid. The grid is rendered, never painted | show a regular polygon other than the square with all corners on a square grid |
| Numbers (`bonse`, `prime-polynomial`) | show numbers as heaps or rows of separate things that one can count | show digits, or hint that a formula makes only primes |
| Zeta | show a thin strip that stays open as far as one sees | close the strip, or put a flower into it |

**The first three heroes, exactly**

- `fermat-right-triangle`. The theorem: x⁴ − y⁴ is never a square, for whole numbers other than 0. Five right triangles, each smaller, **not scaled copies of one
  shape**: the descent gives a new triangle, not a smaller print of the old one. The row ends.
  Use these sides, computed and checked in Lean by Big Pickle (`work/4125-smal`, `Vacuity/Triangles.lean`): 20-21-29, 7-24-25, 8-15-17, 5-12-13, 3-4-5, all at one scale.
  Their areas are 210, 84, 60, 30 and 6, so each is smaller than the one before, and none is a square. They illustrate; they are not a real descent.
- `schur-fermat-mod-p`. A dial with 11 marks, exactly even. Three pegs on marks, one red thread around them. The colour belongs to the thread. No numerals.
- `mathlib-sperner`. Use `mathlib-sperner/layout.json`. It is computed and checked: 15 studs, 16 tiles, three tiles with all colours, the tile of Mācron and the
  way of its thread. Render the studs and the tiles; paint the light, the room and the two friends.

## Style: better with every batch

The style shall grow richer, and the site shall still look like one book. So improve on purpose:

- Keep `lean/art/STYLE.md`: a short log. For each batch: the one or two things that you changed, why, a picture before and after, and whether it stays.
- Change one or two things at a time, on the same block-out and the same seed. Otherwise nobody knows what helped.
- Good places to grow, in this order: hands and tools that really hold things; light with one clear source and soft shadows; materials you can feel (oak, wet
  tile, brass, glass, honey); depth of the room; small true details from the theme's list.
- **Rich is not crowded.** The thing that carries the mathematics is the largest, sharpest and best lit thing. Everything else is quieter. Test: at 200 px wide
  one still sees which theorem it is.
- The two friends stay as in the canon, with exactly one accessory and one tool from the theme. No letters, digits or signs anywhere.
- When a later batch is clearly better, name the older pictures that deserve a new version. Do not repaint them without an answer.
- New workflows and models are welcome as a proposal: the file, its licence, and the same picture made both ways. Only models in `models.json` go into candidates.

## Your report for each batch

At the end of `lean/art/REVIEW.md`, under a heading with the date and the commit:

1. For each picture: the path, the seed, every "must be true" with yes or no, and what you doubt.
2. How many candidates you made, and how many failed on what.
3. What you changed in the style.
4. What stops you: a missing model, the GPU, a brief that is wrong.
