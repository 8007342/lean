## ADDED Requirements

### Requirement: A01 The inventory is the authority
`lean/art/inventory.json` SHALL hold one theme for every theorem and for every other page with art, valid against its schema, and every picture and animation of the site SHALL be an item of a theme. No scene SHALL be painted that is not an item there.

#### Scenario: A picture without a row
- **WHEN** `lean/art/pictures.json` has a chosen picture whose `item` names no item of the inventory
- **THEN** the test fails and names the picture

#### Scenario: A row that claims a picture
- **WHEN** an item has the status `exists` and no line in `lean/art/pictures.json` or no file under `site/art/`
- **THEN** the test fails and names the item

#### Scenario: Counts are computed
- **WHEN** `/progress/` is built
- **THEN** it shows, by kind, how many items exist, are to be remade and are missing, counted from the inventory

### Requirement: A02 What a theme fixes
A theme SHALL state: world, place, time, light, three colours, what Tlatoāni wears and holds, Mācron's arm attachment and what it does, how they act together, the metaphor, what may appear, what may not, three neighbours, a signature of six slots, and its items. Every prompt for a picture of the theme SHALL be built by a script from these fields, so that the same words describe place, outfit and tools in every picture of the theme.

#### Scenario: A hand-written prompt
- **WHEN** a prepared art job has a prompt whose theme part differs from what the script builds from the inventory
- **THEN** `scripts/art_batch.lua prepare` refuses it

#### Scenario: Colours and accents
- **WHEN** a theme's page has accents in `lean/themes.json`
- **THEN** the frame of its pictures uses these accents, and no test relies on colour to tell themes apart

### Requirement: A03 One theme, one page
All rendered pictures and loops on one theorem page SHALL belong to that page's theme. An item of one theme SHALL NOT be shown on the page of another theorem.

#### Scenario: A borrowed picture
- **WHEN** a step's `art` names an item of another theme
- **THEN** the build stops

### Requirement: A04 The rule of distance, by machine
No two themes SHALL share the value of `signature.object`, `signature.place`, `signature.tlatoani` or `signature.macron`, and any two themes SHALL differ in at least four of the six signature slots. Every theme SHALL name three existing themes as neighbours.

#### Scenario: A new theme too near an old one
- **WHEN** a theme is added whose signature has the same object as another
- **THEN** the test fails and names both themes

#### Scenario: Today's themes
- **WHEN** the test runs on `data/art-inventory.json` of this change
- **THEN** it passes for all 74 themes

### Requirement: A05 The rule of distance, by a person
Before the rendered pictures of a family are released, a person who did not write their prompts SHALL sort the chosen pictures of the family and of all their neighbours, shown as shuffled thumbnails 200 px wide without names, to their pages. Every picture SHALL be sorted right. The result SHALL be recorded in `lean/art/distance-checks.json` with date and pictures. An agent's sorting SHALL NOT count.

#### Scenario: One picture sorted wrong
- **WHEN** the record of a family has a picture sorted to the wrong page
- **THEN** the build does not use that picture, and its item counts as `remake`

#### Scenario: No record
- **WHEN** a family has new chosen pictures and no record
- **THEN** the build leaves the new pictures out and says so

### Requirement: A06 What must be true
Every item SHALL have a `mustBeTrue` text written before the picture is made. A candidate SHALL be offered to the operator only after a person has checked each count and relation of that text on the picture, and the check SHALL be recorded with the candidate.

#### Scenario: A wrong count
- **WHEN** "must be true" says seven stones and a candidate shows eight
- **THEN** the candidate is rejected and is not on the chooser page

#### Scenario: A metaphor with a limit
- **WHEN** an item's "must be true" says what the caption must add (as for the linked rings of `ns-space-helicity`)
- **THEN** the item has a `captionMust` sentence, and the build stops if the caption shown with the picture does not contain it

#### Scenario: No honest picture
- **WHEN** a theme has a `noScene` reason
- **THEN** the page has small graphs only at those steps, and the test accepts it

### Requirement: A07 Nothing written in rendered art
Rendered pictures and loops SHALL contain no text, digits, letters, signs of mathematics or logos. Arrows SHALL be plain shapes.

#### Scenario: Text is found
- **WHEN** the text check, or the person, finds a letter or digit in a candidate
- **THEN** it is rejected

### Requirement: A08 The pipeline and its record
A rendered picture SHALL be made in this order: block-out in Blender by a committed Python file; painting with a committed ComfyUI workflow and local models whose licences allow publishing; machine checks; the person's check (A06); the operator's choice; finishing without repainting. `lean/art/pictures.json` SHALL record for each chosen picture: theme and item, block-out file, workflow file and hash, models and licences, seed, steps, date, and that the operator chose it.

#### Scenario: An agent chooses
- **WHEN** a picture has no record of the operator's choice
- **THEN** the build does not publish it

#### Scenario: A model without a licence entry
- **WHEN** a workflow names a model that is not in `lean/art/models.json` with a licence that allows publishing
- **THEN** `scripts/art_batch.lua prepare` refuses the job

#### Scenario: GPU work
- **WHEN** a painting or video job is started
- **THEN** it goes through the queue, one ticket at a time, inside a GPU window

### Requirement: A09 Sizes and budgets of rendered pictures
A hero and a chapter picture SHALL ship as WebP 1600 × 1000 of at most 250 KB and 800 × 500 of at most 90 KB. A scene SHALL ship as WebP 1200 × 750 of at most 180 KB and 600 × 375 of at most 60 KB. Every `img` SHALL have `width`, `height` and `alt`; all but the main picture SHALL have `loading="lazy"`.

#### Scenario: Too heavy
- **WHEN** a file under `site/art/` is over its budget
- **THEN** the test fails and names it

### Requirement: A10 How much art on a page
A theorem page SHALL have exactly one hero item, at most three scenes and at most one loop. A step SHALL show at most one rendered picture and at most one loop. Rendered art SHALL NOT stand between a formula and the Lean that matches it.

#### Scenario: Art inside a pair
- **WHEN** the build would place a scene between the two cells of a pair
- **THEN** it places it after the pair

### Requirement: A11 Art never carries the argument
A theorem page SHALL be complete as a proof explanation with every rendered picture and loop removed: each step keeps its sentence, small graph or reason, example and Lean.

#### Scenario: Missing art
- **WHEN** an item has the status `missing`
- **THEN** the real page shows nothing in its place, no placeholder, and no step loses a part

### Requirement: A12 Captions and alternatives
Every rendered picture SHALL have an `alt` of at most 30 words that says what is seen, and a caption that says what it stands for and never more than the theorem. Under it a fold "About this picture" SHALL name the local models, the licence, and say "a picture for the idea, not a proof".

#### Scenario: A caption about a flow
- **WHEN** a caption is about a flow
- **THEN** it passes `scripts/claims.test.mjs`

### Requirement: A13 Nothing moves by itself
No picture, video or animation SHALL start without a press by the reader. A loop SHALL show a poster and a button whose name contains its length and "no sound". It SHALL stop on a second press and when it leaves the screen, and SHALL play at most three times in a row.

#### Scenario: Opening a page
- **WHEN** a reader opens any page of the site and presses nothing
- **THEN** no element changes its look over time

#### Scenario: Bytes
- **WHEN** a page with a loop is opened and "Play" is not pressed
- **THEN** no video file is requested (`preload="none"`)

### Requirement: A14 Reduced motion
When `prefers-reduced-motion: reduce` is set, a loop SHALL be shown as its three key frames with their sentences and a link "Play the animation anyway", and no CSS transition SHALL run.

#### Scenario: Key frames exist
- **WHEN** an item of the kind `loop` has the status `exists`
- **THEN** three key-frame pictures and their sentences exist, or the test fails

### Requirement: A15 The form of a loop
A loop SHALL be 4 to 8 seconds long, closed, without a sound track, 640 × 400 at 12 pictures a second, shipped as WebM and MP4 of at most 900 KB each with a WebP poster of at most 60 KB, in a `<video muted playsinline preload="none">`. The mean brightness of two pictures that follow each other SHALL differ by at most 10 %.

#### Scenario: A flash
- **WHEN** the check finds two following pictures whose mean brightness differs by more than 10 %
- **THEN** the loop is rejected

#### Scenario: Too long
- **WHEN** a loop is 9 seconds long
- **THEN** the test fails

### Requirement: A16 A loop is described
Every loop SHALL have a visible sentence under it and a fold "What the animation shows" with a description that a reader can use instead of the animation. Print SHALL show the key frames and the description.

#### Scenario: By ear
- **WHEN** a screen reader reaches a loop
- **THEN** it finds a button with a name, and the description after it in the reading order

### Requirement: A17 Which ideas get a loop
A rendered loop SHALL be made only for an item of the kind `loop` in the inventory. A theme SHALL have at most one. A new loop item SHALL say in `purpose` what movement a still picture cannot show.

#### Scenario: Two loops
- **WHEN** a theme has two items of the kind `loop`
- **THEN** the test fails

### Requirement: A18 The characters
In every rendered picture Tlatoāni and Mācron SHALL follow the canon guidelines of the macron.dev repository (the checklists of its sections 45 to 47), with exactly the accessory, tool and arm attachment of the theme. The block-out figures SHALL come from `lean/art/tools/figures.py` until the operator names other models.

#### Scenario: A second accessory
- **WHEN** a candidate shows Tlatoāni with an accessory that the theme does not name
- **THEN** the person's check rejects it

### Requirement: A19 One painting for light and dark
A rendered picture SHALL be shown unchanged in the light and the dark theme, on a frame in the page's card colour. Its mean brightness SHALL be between 25 % and 80 %.

#### Scenario: Too bright
- **WHEN** a candidate's mean brightness is 86 %
- **THEN** the machine check rejects it
