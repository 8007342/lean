# Design: the Proof Format

One format for every theorem page of lean.tlatoani.net, and a guided path through all of them. The operator's request is quoted in
`proposal.md`. This design is written for an implementer who has only this repository.

## 1. Reading order

| # | File | What it settles | Read it if you … |
|---|---|---|---|
| 1 | `proposal.md` | Why, for whom, what changes, what stays | always |
| 0 | `START.md` | For the agent that builds this: the first hour, what waits for the operator, how to report | build it |
| 2 | `mockup/index.html` | One theorem page in the format. Open it in a browser, narrow and wide, light and dark | always, before the text |
| 3 | `design/01-journey.md` | The first-time visitor, minute by minute; the path; landmarks; other readers; **how a new theorem joins** | build `/learn/`, or add a theorem |
| 4 | `design/02-anatomy.md` | The page and one step; interleaving; step links and nested steps; addresses; no script; print | build pages |
| 5 | `design/03-columns.md` | One and two columns: three layouts compared, one chosen | build pages |
| 6 | `design/04-lean-latex.md` | Highlighting, folding, copying, popups, marks, teaching Lean | build pages |
| 7 | `design/05-bugs.md` | The report link, the two issue forms, what is public | build reports |
| 8 | `design/06-art.md` | Graph, stepped picture, art or loop; the pipeline; "must be true"; animations; the Blender models | make pictures |
| 9 | `design/07-themes.md` | Themes, the rule of distance, every picture that exists or is missing | make pictures |
| 10 | `design/08-interference.md` | The rules that protect the reader, each with its reason; the research and how far it was checked | review anything |
| 11 | `design/09-quality.md` | Accessibility, budgets, privacy, print, translation, what must not break | always |
| 12 | `design/10-data.md` | Files and formats; carrying over; levels 0 to 3 | write data or the build |
| 13 | `design/11-worked-example.md` | Station 1 complete, with real Lean and real numbers | write data |
| 14 | `specs/*/spec.md` | The requirements, to be tested | always |
| 15 | `tasks.md` | Phases, checks, what the operator is asked | plan work |

Data in `data/`: `art-inventory.json` with its schema, `journey.json`, `example/` (three files), `issue-templates/` (two forms).
Sections of the design files are numbered `<file>.<section>`: "6.4" is section 4 of `design/06-art.md`.

## 2. The design in one page

- **A theorem page stays one page at its address.** It gains a frame (station bar, "new at this station", view bar) and a fixed
  anatomy for the claim and for every step: one sentence, a small graph, an example with numbers, the explanation, mathematics and
  Lean side by side with matching marks, "easy to miss", what it uses, and a quiet link to report a problem.
- **Steps are links, not hidden panels.** All steps are on the page. A reader may choose "one at a time"; then each step has its own
  address and the Back button works. A step may hold lettered sub-steps. Two levels, no more.
- **Two columns are paired rows**: words left, their Lean right, one scroll. Wide screens start with two, phones with one, a toggle
  between. The choice is kept in the browser.
- **Lean and LaTeX fold everywhere.** Statements start open and proofs closed, because a person must read the statement. Names and
  signs open popups on a press. Everything is highlighted at build time.
- **Pictures come in four kinds** with a strict order of preference: a computed graph for every step; a stepped picture where a number
  changes; rendered art to arrive and to remember; a rendered loop only for twelve movements. Rendered art never carries the argument,
  never contains text, and every piece has a written "must be true" that a person counts on the picture.
- **Every theorem has a theme**, and no two share a place, an object, a tool or an arm attachment. A machine test and a person's
  sorting test keep them apart.
- **A guided path** `/learn/` leads from the first example through every theorem to four landmarks. Landmarks say what was proved on
  the way, what that does not show, and where the problem stands, in the words of `lean/programme.json` only.
- **Nothing is counted by hand.** A new theorem must bring a station, a theme and art rows, or a test fails.
- **The reader is not tracked.** One small entry in the browser's own storage. No script is needed to read anything.

## 3. Choices made, and what was rejected

| Question | Chosen | Rejected, and why |
|---|---|---|
| Steps | Links to anchors on one page; optional "one at a time" | ARIA tabs with panels: content hidden without a script, no address for a step, Back does not work. A page for each step: breaks today's addresses and "find in page" |
| Nesting | Two levels, then a fold | Free depth: a map harder than the proof |
| Two columns | Paired rows (B), with a sticky right cell | Story and record as two scrolls (A, the plan of `proof-shows`): partners drift apart. A Lean rail that follows the scroll (C): needs a script, changes under the reader's eyes |
| Default of Lean | Statements open, proofs closed | All closed: hides what only a person can check. All open: a wall of code for a beginner |
| Popups | On a press | On hover: no equal on touch, covers the line |
| Matching | Letters a, b, c with line styles | Colour alone; lines drawn between the columns (break on wrap and in print) |
| Motion | Stepped SVG pictures by radio buttons; loops only on a press | Autoplay; animated WebP (cannot pause); a script-driven canvas |
| Art | Supports, never argues; at most one piece in a step | Art in every step: about 150 more pictures, and attention pulled off the argument |
| Themes | A unique signature, tested | A shared look for a family: readers mix up the family's theorems |
| Data | Prose stays in `.md`; a JSON beside it; cards reused for the claim | One large JSON for each theorem (prose in JSON is hard to write and review); Lean copied into data (it goes stale) |
| Script | A second file `proof.js`, 6,144 bytes | Raising the limit of `site.js` |
| Reports | Two GitHub issue forms, filled in by the link | One form (labels cannot be set by an address for every reporter); a form on our own server (needs a server and stores personal data) |
| Order of the path | By the mathematics a reader needs | The operator's order of the four famous problems: see D1 |

`proof-shows` (story and record as two views) is replaced by this change where they differ: its story is the left side, its record the
right side and the folds. `human-proof-cards` and `human-needed` stay as they are; this change reuses their cards, marks, pictures and words.

## 4. Numbers on 2026-12-27 (commit 1a7d4b75, and the theorems added later)

- 67 theorems on the board, none marked "coming" (1.9). 409 steps; 147 have a small graph, so **262 are missing**; no step has a structured example.
- Rendered art (67 theorem themes and 8 other pages): heroes 30 exist, **2 to remake, 55 missing**; scenes **84 missing**; chapter pictures **8 missing**. So **147 rendered pictures are missing**.
- Animations: loops **12 missing**; stepped pictures **68 missing**.
- **46 theorem pages of the board have no rendered art at all**: bar-tiling, conway-soldiers, fibonacci-nim, kings, knight-tour, l-tiles, peg-solitaire, lights-out, bricks, dominoes, bonse, prime-polynomial, zeta-zero-free-region, ns-enstrophy-plane, ns-plane-global, ns-space-short-time,
  ns-space-continuation, ns-space-spin, ns-space-slow, ns-comes-to-rest, ns-space-trouble-early, ns-space-certificate, ns-plane-max-spin, ns-film-backwards, ns-friction-arrow, ns-start-decides, ns-spin-grows-smooth, ns-mirror-walls, ns-plane-frictionless, ns-space-frictionless-short, anning-erdos, mathlib-sperner, hidden-orchard-squares, lattice-polygons, p-in-np, reduction-to-p, reduction-to-np, np-union, np-complete-fast, sat-in-np,
  fermat-right-triangle, schur-fermat-mod-p, ns-space-helicity, ns-plane-friction-to-zero, ns-space-friction-to-zero, ns-space-same-height. The seven problem pages and the index of `/millennium/` have none either.
- Of the 21 heroes that theorem pages have, 2 are from the present pipeline and 19 from the older one.

## 5. Decisions for the operator

Each has a recommendation. The implementer goes on with the recommendation where it says "default", and waits where it says "wait".

| # | Decision | Recommendation |
|---|---|---|
| D1 | Order of the four landmarks. You wrote: Navier–Stokes, Fermat, Riemann, P versus NP. The path reaches Fermat, Riemann, Navier–Stokes, P versus NP | Keep the path's order: the Fermat theorems need school mathematics only and must come second. `/learn/` can still list the four in your order. Default |
| D2 | Paint the 17 older heroes again, besides the 2 remakes that the rule of distance asks for? | Only the 2 now. Decide about the 17 after the sorting test of each family. Default |
| D3 | A way to report without GitHub: which address? | A mail address for the project, shown as text. Until you name one, the page offers text to copy. Wait (for the address only) |
| D4 | Licence of the pictures. The repository is GPL-3; pictures are not code | Say on the site: pictures CC BY-SA 4.0, made with local models named in `lean/art/models.json`. **Decided by the operator, 27 December 2026: yes.** See `lean/art/LICENCE.md` |
| D5 | A link "Open in the Lean web editor" beside statements | No, for now: it sends the reader to another host. "Copy with imports" is enough. Default |
| D6 | The Blender models. macron.dev holds no `.blend` file, only Python that builds the figures. Are there sculpted models elsewhere? May `lean/art/tools/figures.py` be used as the working models? | Use `figures.py`. Default, until you point to other models |
| D7 | Copy the animation workflows and tools from macron.dev into `lean/art/` (it has no licence file) | Yes, with a line of provenance, since both are yours. Wait |
| D8 | Loops as WebM and MP4 need an encoder in the forge; `ffmpeg` could not be installed where this was designed | Add the encoder to the forge image, or allow it on the host through the queue. Wait (phase 5 only) |
| D9 | A Content-Security-Policy for the site (there is none) | Yes, as its own task, tried on the preview, with a wider line for `/board/`. Default: not before the pilot is released |
| D10 | GPU windows: about 56 hours in all | One family for each window, alternating with proofs as you approved. Say if more windows may be used. Default |
| D11 | Two columns for Human Needed cards | Last phase, optional. Default: not built until asked |
| D12 | The reading test with five people after the pilot (8.5) | Do it: it is the only check of the format that is not our own opinion. Wait: you find the people |

## 6. What worries the designer

1. **Volume.** 262 graphs, 409 examples, 147 pictures, 12 loops. Quality will fall if it is rushed; the levels of 10.6 exist so that a page can be released honest and unfinished.
2. **Art that lies.** A painting model does not count. Every count must be made by a person on the picture, and many candidates will fail.
3. **Art that distracts.** The research named in 8.4 warns against exactly the decoration that is asked for. The design keeps art out of the argument; the reading test must show whether that is enough.
4. **Examples with wrong numbers.** They are remembered better than theorems. Only numbers that the build checks should be released.
5. **The hard stations.** For the flow theorems a true picture from life is rare. Some steps should have a graph and no art, and say so.
6. **The models.** Without sculpted models, identity rests on reference sheets, and drifts between pictures of one theme.

## 7. Words used in the specs

"The build" is `node scripts/build-pages.mjs`. "A theorem page" is `/p/<id>/` for an id of `lean/problems.json`. "Level" is the level
of design 10.6. "The inventory" is `lean/art/inventory.json` (here `data/art-inventory.json`). "The path" is `/learn/` with
`lean/journey.json` (here `data/journey.json`). Requirements are numbered P (pages), J (journey), A (art), R (reports).
