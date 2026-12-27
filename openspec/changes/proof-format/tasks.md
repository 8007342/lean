# Tasks

Every phase ends in a state that can be released: all gates of `CLAUDE.md`, section 2, pass, and no page is worse than before.
"Operator" marks what only the operator can do. "GPU" marks work that runs only in a GPU window, through the queue, one ticket at a time.
Decisions D1 to D12 are in `design.md`, section 5. Tasks marked ∥ can be done by different forges at the same time: they touch different files.

**Pilot theorems:** `example-exists-prime-ge` (the first station; worked out in `design/11-worked-example.md`) and **`ns-space-spin`** as
the hard one. Reasons for the second: seven steps and no picture at all today; no rendered art; long project definitions; a
statement of a special field; and its texts fall under the wording rules for flows. If the format works there, it works everywhere.

## 0. Ground (no visible change)
- [ ] 0.1 Take `scripts/addresses.snapshot.json` from the built site: every page and fragment id. Test: all still exist (P01)
- [ ] 0.2 Move `data/art-inventory.json` → `lean/art/inventory.json`, its schema beside it, `data/journey.json` → `lean/journey.json`; add `item` to each entry of `lean/art/pictures.json`
- [ ] 0.3 `scripts/proof-format.test.mjs`: schema, a theme and a station for every problem and the reverse, `coming`, rule of distance, items against `pictures.json`, `stepPictures` against a fresh count (J02, J03, A01, A04)
- [ ] 0.4 Nothing is marked `coming` at 1a7d4b75. If a theorem has joined the board since, write its station, theme and art rows (1.9); read the four newest themes (helicity, two of friction to zero, same height) against their locked statements
- [ ] 0.5 `lean/proof/words.json`, `lean/proof/moved.json`, `lean/reports.json` (empty), `plan/pictures.md` (the table of picture types), `plan/reports.md` (triage)
- [ ] 0.6 `CLAUDE.md`, section 3: `proof.css` and `proof.js` are written by hand; a new problem also needs a station, a theme and art rows; `lean/reports.json` is kept by a person
- Check: all gates; the built site is byte for byte as before. Operator: nothing.

## 1. The frame, on all theorems at level 0
- [ ] 1.1 `scripts/proof-convert.mjs`: `id:` lines and level-0 JSON for every theorem; the comparison test (P33); then the converter leaves the gates
- [ ] 1.2 `scripts/proof-data.mjs`: read and check `.md` and JSON (P32, P04 to P06, P15, P21, P22), with tests on broken data, as `human-cards.mjs` has
- [ ] 1.3 Page: order of blocks, station bar, "New at this station", step links, step head and foot, uses and used by (P02, P03, P09, P23, J04, J05)
- [ ] 1.4 `site/proof.css`: pairs, one and two columns by container query, marks with line styles, folds, print (P12 to P15, P18, P26)
- [ ] 1.5 `site/proof.js` under 6,144 bytes: view bar, memory, one step at a time, copy, focus (P10, P13, P19, P25, P30); its size test
- [ ] 1.6 Popups for Lean signs and Mathlib names inside displayed Lean; highlighting in popups and of LaTeX source (P17, P20)
- [ ] 1.7 ∥ Reports: `scripts/proof-report.mjs`, the two issue forms, the fold, `lean/reports.json` on the page (R01 to R12)
- [ ] 1.8 Look at three pages at 320, 768 and 1280, light and dark, with and without scripts, and in print preview
- Check: all gates; address snapshot; axe-core on three pages (P28); budgets (P29).
- Operator: looks at the frame on the preview; D3 (contact), D5 (web editor), D9 (CSP, own task after release).

## 2. Pilot: two theorems at level 1, and the path
- [ ] 2.1 `example-exists-prime-ge` from `data/example/`: the picture type `factorialPlusOne`, nested marks, the Mathlib snapshot and its test (P07, P11, P16, P35), `lean/proof/checks.json`
- [ ] 2.2 `ns-space-spin` at level 1: seven sentences, seven examples, seven pictures or reasons, marks, "Read it piece by piece", a stepped picture at the claim. New picture types only by the rule of design 2.4
- [ ] 2.3 Stepped pictures (P24)
- [ ] 2.4 ∥ `/learn/`, `/learn/how-lean-checks/`, `/learn/reading-lean/`, the four landmarks, the block on the home page, the menu line (J01, J07 to J13); wording tests for landmarks (J09)
- [ ] 2.5 A cold read by an agent that has seen nothing of this, for mistakes only. It does not count as a reader
- [ ] 2.6 A person with a screen reader reads station 1; Safari and Firefox; 200 % and 400 % zoom
- [ ] 2.7 Operator: the reading test with five people (design 8.5, D12); write `plan/proof-format-readers.md`; change the format before phase 3
- Check: all gates; both pages at level 1 by the build's own count; `/progress/` shows levels.
- Operator: reads both pages; D1 (order of landmarks); says "go" for the families.

## 3. Families at level 1 (words, graphs, examples; no GPU)
One task for each family; each theorem is two files, so forges can work at once ∥. Order of the path:
- [ ] 3.1 Fermat's whole numbers (2 theorems)
- [ ] 3.2 Counting and colouring (12)
- [ ] 3.3 The primes (6)
- [ ] 3.4 The zeta function (3)
- [ ] 3.5 Tools of analysis (5)
- [ ] 3.6 Flows (the rest of the chapter, with the theorems that joined)
- [ ] 3.7 Machines (4)
- [ ] 3.8 For each family: a second forge attacks each file. Is an example wrong? Does a sentence say more than the Lean? Is a trap missing?
- Check for each family: gates; every number of every example in `lean/proof/checks.json`; the cold read of 2.5.
- Operator: after each family, a look at one page of it. A family is released when its pages are at level 1.

## 4. Rendered pictures (level 2), family by family
For each family, in this order. Steps a, b, e, g run outside the GPU window and ∥ with phase 3.
- [ ] 4.a Read each theme against the locked statement; correct `mustBeTrue`; the machine test of distance
- [ ] 4.b Block-outs in Blender (CPU, through the queue as `build`): one Python file for each item; a person counts "must be true" on the grey render
- [ ] 4.c GPU: paint candidates (4 for a hero, 3 for a scene), prepared and collected with `scripts/art_batch.lua`
- [ ] 4.d Machine checks, then a person's check of every "must be true" (A06, A07, A18, A19)
- [ ] 4.e Operator: chooses on the chooser page
- [ ] 4.f A person: the sorting test of the family with its neighbours; record it (A05)
- [ ] 4.g Finish, provenance, alt texts and captions, pages (A08, A09, A12)
- Families and their missing rendered pictures (from the inventory; count again before starting): gate and first station; Fermat; counting; primes (with the remake of `mertens-second`); zeta; analysis (with the remake of `ns-ladyzhenskaya`); flows (the largest: three windows); machines; the path (8 chapter pictures and its hero); the Millennium pages (8); CentiLEAN (1)
- First of all: the 37 theorem pages that have no rendered picture today get their hero. This may begin now, before the pilot: see "The painting forge" in `START.md`
- Operator: D2 (older heroes), D4 (licence of pictures, before the first new picture is published), D6 (models), D10 (windows).

## 5. Loops (level 3)
- [ ] 5.1 Operator: D7 (workflows from macron.dev), D8 (encoder). Nothing starts before both
- [ ] 5.2 Bring the workflows and tools over with provenance; the video model into `lean/art/models.json` with its licence checked at the model's own licence file
- [ ] 5.3 The loop block on the page: poster, press to play, reduced motion, description, print (A13 to A16), tested with one stand-in clip that is not published
- [ ] 5.4 Pilot loop: `example-exists-prime-ge` (CPU block-out animation, then GPU), checks on three key frames, operator's choice
- [ ] 5.5 The other eleven, one for each GPU window, in the order of the path
- Check: file sizes, length, brightness check, no request before "Play".
- Operator: chooses each loop.

## 6. Later, only when asked
- [ ] 6.1 Two columns for the cards of Human Needed (D11)
- [ ] 6.2 Content-Security-Policy (D9)
- [ ] 6.3 The older heroes again (D2)
- [ ] 6.4 Archive this change; move the requirements into `openspec/specs/`

## Done, for one theorem

A theorem is done in the Proof Format when all of this holds, and the build computes it:

1. Its station, theme and art rows exist and pass the tests (J03).
2. Every step and sub-step has: kind, one sentence, a picture or a reason, an example with checked numbers or a reason, marks and a reading where it has Lean.
3. Its claim has the cards, "Read it piece by piece" and a stepped picture.
4. No step has more than 150 words without a picture, example, formula or Lean.
5. Its hero and scenes exist, were checked against "must be true" by a person, were chosen by the operator, have provenance, and its family passed the sorting test.
6. Its loop exists, if the inventory has one.
7. The page passes: addresses, accessibility check, budgets, 320 and 1280, light and dark, no script, print.
8. A second forge has attacked its data, and a person has looked at the page.

Level 1 is points 1 to 4 and 7; level 2 adds 5; level 3 adds 6. `/progress/` shows the level of each theorem. Point 8 is recorded in the journal of the run.
