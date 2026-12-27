## ADDED Requirements

### Requirement: P01 One page and its old addresses
Every theorem SHALL keep exactly one page at `/p/<id>/`, and every address that worked before this change SHALL still lead to the same content.

#### Scenario: The snapshot of addresses
- **WHEN** the test compares the built site with `scripts/addresses.snapshot.json`, taken before the first change
- **THEN** every page and every fragment id in the snapshot exists, and the test fails naming any that is gone

#### Scenario: A step keeps its number
- **WHEN** a page had `#proof-3` before
- **THEN** `#proof-3` is the step with the same title or has an entry in `lean/proof/moved.json` that the page follows

### Requirement: P02 The order of a theorem page
A theorem page SHALL have these blocks in this order: main picture, title block, station bar, "New at this station", view bar,
"How far to trust it", the claim, the steps, "What you can do now", and then the blocks of today. The claim SHALL come before every step.

#### Scenario: The order is tested
- **WHEN** the test reads any built theorem page
- **THEN** the elements `[data-pf="station"]`, `[data-pf="new"]`, `[data-pf="view"]`, `#result`, `#statement`, `#proof`, `#next` occur in this document order

### Requirement: P03 The parts of a step
Each step and sub-step SHALL show its parts in the order of design 2.2: head, one sentence, picture, example with numbers,
explanation, mathematics, Lean, easy to miss, art or loop, uses, foot. A part that is absent SHALL leave no empty box.

#### Scenario: A step at level 1
- **WHEN** a theorem is at level 1 or more
- **THEN** every step has a head with "Step n of m" and a kind, a sentence (`say`), and a foot with a report link

#### Scenario: The order inside a step
- **WHEN** a step has a picture, an example and Lean
- **THEN** in document order the picture comes before the example, and the example before the Lean

### Requirement: P04 One sentence for each step
At level 1 every step SHALL have a `say` text of at most 30 words in at most two sentences. It SHALL be the first text of the step after its head.

#### Scenario: Too long
- **WHEN** a `say:` line has 31 words or three sentences
- **THEN** the build stops and names the file and the step

### Requirement: P05 A picture for every step
At level 1 every step and sub-step SHALL have a picture of the catalogue in `scripts/pictures/` or a `noPicture` reason of at least 20 characters.

#### Scenario: Neither
- **WHEN** a step has neither `picture`, `figure:` nor `noPicture`
- **THEN** the build stops and names the step

#### Scenario: A picture about something else
- **WHEN** a picture's type lists a Lean name in `about` that does not stand in the Lean shown in the step
- **THEN** the build stops, as it does for the cards

### Requirement: P06 An example with numbers for every step
At level 1 every step and sub-step SHALL have an `example:` line of at most three sentences or a `noExample` reason. It SHALL be shown under the heading "With numbers".

#### Scenario: A wrong number
- **WHEN** an entry of `lean/proof/checks.json` for an example evaluates to false
- **THEN** the test fails and names the example

#### Scenario: A number nobody checked
- **WHEN** a theorem at level 2 has an `example:` line with digits and no entry in `lean/proof/checks.json`
- **THEN** the test fails

### Requirement: P07 Numbers in pictures are computed
Every number shown in a small graph, a stepped picture or a table marked `computed` SHALL be produced by the build from the data of the picture, never typed.

#### Scenario: The table of the first station
- **WHEN** the build draws the table of step `build` of `example-exists-prime-ge`
- **THEN** it shows for n = 0 to 7 the values 2, 2, 3, 7, 25, 121, 721, 5041 and the factors 2, 2, 3, 7, 5, 11, 7, 71, and stops if the data says otherwise

### Requirement: P08 Rhythm
On a theorem page at level 1, no run of explanation of more than 150 words SHALL stand without a picture, an example, a formula or a block of Lean directly before or after it.

#### Scenario: A wall of text
- **WHEN** a step's explanation has 151 words
- **THEN** the build stops and says that the step must be split

### Requirement: P09 Step links
Above the steps there SHALL be a `nav` with an ordered list of links, one to each step, and inside a step with sub-steps a second list with letters. The links SHALL NOT use `role="tab"`. The link of the step in view SHALL carry `aria-current="step"`.

#### Scenario: Without a script
- **WHEN** scripts are off
- **THEN** every step link jumps to its step, and every step and sub-step is visible

#### Scenario: Three levels
- **WHEN** a `.md` file has a `####` heading
- **THEN** the build stops: the third level is a fold in the JSON

### Requirement: P10 One step at a time
With scripts on, the reader SHALL be able to choose "One at a time". Then only the step named by the address is shown, "Back" and "Next" change the address to `#proof-<n>` or `#proof-<n><letter>`, the browser's Back button returns to the step before, and the focus moves to the heading of the step shown.

#### Scenario: A shared address
- **WHEN** a reader in this view opens `/p/example-exists-prime-ge/#proof-2c`
- **THEN** step 2 and its sub-step c are shown, the other steps are not, and the link "c" has `aria-current="step"`

#### Scenario: An address that is not a step
- **WHEN** the address is `#refs` or `#lean-ExistsPrimeGe` in this view
- **THEN** the target is shown and reachable, and no step is forced closed over it

#### Scenario: Find in page
- **WHEN** the browser supports `hidden="until-found"`
- **THEN** steps that are not shown are hidden with it, so that a search in the page finds and opens them

### Requirement: P11 Sub-steps
A step MAY have up to 8 sub-steps, written as `###` headings and shown with the letters a to h. A sub-step SHALL have the parts of a step, and SHALL NOT have sub-steps of its own.

#### Scenario: The first station
- **WHEN** the page of `example-exists-prime-ge` is built from the files in `data/example/`
- **THEN** step 2 has the sub-steps `#proof-2a`, `#proof-2b`, `#proof-2c`, `#proof-2d` with the titles "Build a number", "It is prime", "It is at least n", "Hand over the three things"

### Requirement: P12 Pairs
Where a step or the claim has both a human side with marks and Lean with marks, the two SHALL be shown as a pair: the human side first in the document, labelled "In words" or "In mathematics", the Lean second, labelled "In Lean". In two columns the tops of the two cells SHALL be aligned.

#### Scenario: One column
- **WHEN** `main` is narrower than 40rem
- **THEN** the Lean cell follows the human cell at full width and the page does not scroll sideways

### Requirement: P13 Two columns and the toggle
The view bar SHALL offer "One" and "Two" columns when `main` is at least 40rem wide. Without a stored choice the page SHALL use two columns when `main` is at least 64rem wide, or at least 48rem wide on a screen that is wider than high, and one column otherwise. The choice SHALL be stored in this browser and applied to every theorem page. A column SHALL never be narrower than 18rem.

#### Scenario: Default at 1280
- **WHEN** a reader without stored choices opens a theorem page in a window 1280 px wide
- **THEN** pairs have two columns of equal width

#### Scenario: A phone on its side
- **WHEN** a reader without stored choices opens a theorem page in a window 844 px wide and 390 px high
- **THEN** pairs have two columns, the toggle is shown with "Two" pressed, and `document.documentElement.scrollWidth` is at most 844

#### Scenario: A tablet upright
- **WHEN** the window is 768 px wide and 1024 px high, without stored choices
- **THEN** there is one column and the toggle is shown

#### Scenario: A small phone on its side
- **WHEN** the window is 667 px wide and 375 px high and the reader presses "Two"
- **THEN** pairs have two columns and the page does not scroll sideways

#### Scenario: Default at 320
- **WHEN** the window is 320 px wide
- **THEN** there is one column, the toggle is not shown, and `document.documentElement.scrollWidth` is at most the window's width

#### Scenario: Without a script
- **WHEN** scripts are off
- **THEN** the page has the same default columns, by CSS alone

#### Scenario: The pinned panel takes the room
- **WHEN** two columns are chosen and the pinned definitions leave less than 36rem for the pairs
- **THEN** the page shows one column while the panel is open, and the stored choice stays "two"

### Requirement: P14 What takes the full width
Heads, the sentence, pictures, examples, rendered art, loops, uses and the foot SHALL take the full width of the step, with running text kept to at most 46rem. A small graph that belongs to the marked pieces of a pair SHALL stand in the human cell of that pair. A small graph SHALL NOT be scaled below the size at which its text is 13 px.

#### Scenario: A graph in a narrow place
- **WHEN** a graph would have text below 13 px
- **THEN** it scrolls inside its own box with `overflow-x: auto` and the page itself does not scroll sideways

### Requirement: P15 Marks match the two sides
A marked piece of the words or formula and the piece of Lean that says the same SHALL carry the same letter a, b or c, shown by a letter in a box, a tint, and a line style (a solid, b dashed, c double). A pair SHALL have at most three letters.

#### Scenario: A letter on one side only
- **WHEN** `math` has `[[b|…]]` and `lean.mark` has no `b`, or the reverse
- **THEN** the build stops and names the step

#### Scenario: The Lean changed
- **WHEN** a marked piece does not occur exactly once in the block named by `lean.from`
- **THEN** the build stops and names the step and the piece

#### Scenario: Crossing marks
- **WHEN** two marked pieces overlap without one lying wholly inside the other
- **THEN** the build stops

#### Scenario: Without colour
- **WHEN** the page is shown in forced-colours mode or printed in black and white
- **THEN** each mark still shows its letter and its line style

#### Scenario: By ear
- **WHEN** a screen reader reads a marked piece on either side
- **THEN** it hears "mark a" before it and "end of a" after it

### Requirement: P16 Lean is never copied into data
Every Lean text on a theorem page SHALL be cut by the build from a file under `lean/LeanBoard/` or from a snapshot under `lean/proof/mathlib/`. Data files SHALL name declarations and pieces, and SHALL NOT be the source of displayed code.

#### Scenario: A Mathlib snapshot is stale
- **WHEN** `lean/.lake` is present and a snapshot differs from the lines of the Mathlib file that its header names
- **THEN** the proof check fails and names the snapshot

#### Scenario: Credit for Mathlib
- **WHEN** a step shows a Mathlib declaration
- **THEN** the block is labelled "From Mathlib, not written here", with the authors named in the header of that Mathlib file, the licence and a link to the file at the pinned revision

### Requirement: P17 Highlighting
Every block of Lean and every block of LaTeX source on a theorem page SHALL be highlighted at build time with CSS classes. Pages SHALL contain no `style` attribute and no inline `<style>` or `<script>` for this.

#### Scenario: A popup with code
- **WHEN** a popup holds Lean of at most 12 lines
- **THEN** it is highlighted with the same classes

### Requirement: P18 Folding
Every block of Lean and every block of LaTeX source SHALL be inside a `<details>`. At first, statements and definitions SHALL be open, proofs closed, LaTeX source closed, and rendered formulas always visible. The summary of a closed proof SHALL say "Checked by the Lean kernel" and its length in lines.

#### Scenario: Fold all and open all
- **WHEN** the reader presses "Fold all"
- **THEN** every Lean and LaTeX fold on the page closes, the choice is stored, and "Open all" opens every one except whole files

#### Scenario: A link into a closed fold
- **WHEN** an address names an id inside a closed fold
- **THEN** the fold opens and the target is in view

#### Scenario: Nothing a person must check is closed by default
- **WHEN** a reader without stored choices opens any theorem page
- **THEN** the Lean statement of the theorem and of every definition it rests on is visible without a press

### Requirement: P19 Copying
With scripts on, every block of Lean and of LaTeX source SHALL have a "Copy" button that copies the plain source without mark letters or hidden words, and confirms in a live region. The Lean statement of the theorem SHALL also offer "Copy with imports".

#### Scenario: Selecting by hand
- **WHEN** a reader selects a marked Lean block with the mouse and copies it
- **THEN** the clipboard holds the Lean source only

### Requirement: P20 Popup definitions
Names of project declarations, names of Mathlib declarations known to `lean/graph.json` or `lean/explain/refs.json`, and Lean signs with a reading in `lean/human/common.json` SHALL be buttons with `popovertarget` inside displayed Lean and in text. A popup SHALL open on click, tap, Enter or Space, and SHALL NOT open on hover.

#### Scenario: Keyboard
- **WHEN** a reader tabs to a trigger and presses Enter, then Escape
- **THEN** the popup opens, then closes, and the focus is on the trigger again

#### Scenario: A sign without a reading
- **WHEN** displayed Lean contains a sign of the list in design 4.4 that has no reading
- **THEN** the build stops and names the sign

#### Scenario: Once in a block
- **WHEN** `∃` occurs three times in one block
- **THEN** only the first is a trigger

#### Scenario: Without popover support
- **WHEN** the browser has no `popover`
- **THEN** the trigger leads to the entry in `#refs`

### Requirement: P21 Read it piece by piece
At level 1 the claim, and every step whose Lean is a statement, SHALL have a list "Read it piece by piece" whose Lean pieces, in order, cover the shown declaration with only white space between them.

#### Scenario: A piece is skipped
- **WHEN** the pieces of `read` leave out `∧`
- **THEN** the build stops and names what is not covered

### Requirement: P22 Easy to miss
A step SHALL show at most two warnings, each directly after the Lean it is about, yellow for "Easy to miss" and red with the words "This changes the meaning" for `changes`. A warning SHALL name a piece that occurs in the step's Lean.

#### Scenario: Three warnings
- **WHEN** a step has three entries in `miss`
- **THEN** the build stops

### Requirement: P23 Uses and used by
Every step SHALL end with a line that names what it uses (earlier steps, project definitions, other theorems of the site, named Mathlib theorems) and where it is used, taken from `lean/graph.json` and the step data, each as a popup or a link.

#### Scenario: A borrowed step
- **WHEN** step 1 of `example-exists-prime-ge` is built
- **THEN** it names `Nat.exists_infinite_primes` as from Mathlib, with a link to the step that shows it

### Requirement: P24 Stepped pictures
A stepped picture SHALL have 3 to 6 frames, each drawn by the build, switched by radio buttons in a `fieldset` without any script, each with a sentence. It SHALL NOT change frame by itself.

#### Scenario: Print
- **WHEN** the page is printed
- **THEN** every frame is printed with its sentence

#### Scenario: Every claim has one
- **WHEN** a theorem is at level 1
- **THEN** its claim has a stepped picture or a `noMotion` reason

### Requirement: P25 Without a script
With scripts off, a theorem page SHALL show every block and every step, open as in the defaults; step links, folds, popups and stepped pictures SHALL work. Only "one at a time", copy buttons, pinning, the toggle and remembered choices MAY be absent, and their controls SHALL NOT be shown.

#### Scenario: A control that would do nothing
- **WHEN** scripts are off
- **THEN** no button of the view bar is visible

### Requirement: P26 Print
The print view SHALL show all steps and sub-steps in order whatever the view, the folds as in the defaults, every popup once at the end, and SHALL NOT show the view bar, step links, buttons, report links or the menu.

#### Scenario: Printed from "one at a time"
- **WHEN** the reader prints while only step 2 is shown
- **THEN** all steps are printed

### Requirement: P27 The view changes arrangement only
No stored choice and no control SHALL remove content that a person must check from the page: the Lean statement, the definitions it rests on, warnings, and "How far to trust it" are present in every view.

#### Scenario: Fold all
- **WHEN** "Fold all" is stored
- **THEN** the statement's fold is closed but present, with a summary that names it, and one press opens it

### Requirement: P28 Accessibility
Theorem pages and the pages of `/learn/` SHALL meet WCAG 2.2 level AA. Headings SHALL not skip a level. Targets SHALL be at least 44 × 44 px for buttons, summaries and step links, and 24 × 24 px for triggers inside text. Text contrast SHALL be at least 4.5 and meaningful lines 3, in light and dark.

#### Scenario: The automatic check
- **WHEN** axe-core runs on the built pilot pages in light and in dark
- **THEN** it reports no finding of the level "serious" or "critical"

#### Scenario: Zoom
- **WHEN** a page is shown at 320 CSS px, or at 400 % zoom in a window of 1280 px
- **THEN** the page does not scroll sideways

### Requirement: P29 Budgets
`site/site.js` SHALL stay at most 10,240 bytes. `site/proof.js` SHALL be at most 6,144 bytes, loaded with `defer` on theorem pages and `/learn/` only. A theorem page SHALL make no request to another host, SHALL fetch no picture but the main one before scrolling, and its HTML SHALL be at most 160 KB compressed with brotli.

#### Scenario: The limits are tests
- **WHEN** `node --test scripts/*.test.mjs` runs
- **THEN** it fails if either script is over its limit, or if a built page contains an `http` address in `src`, `srcset`, `poster` or a stylesheet `href`

#### Scenario: A page is too heavy
- **WHEN** a built theorem page is over 160 KB compressed
- **THEN** the test fails and names the page and its size

### Requirement: P30 Storage and privacy
The format SHALL store in the browser one `localStorage` key, `pf`, of at most 2,048 bytes, holding only: a version, the id of the last station, the ids of visited stations, the column choice, the step view, the fold choice. It SHALL set no cookie and SHALL send nothing about the reader to any server.

#### Scenario: Storage refuses
- **WHEN** `localStorage` throws or is absent
- **THEN** the page works with the defaults and shows no error

#### Scenario: Forget
- **WHEN** the reader presses "Forget my place" on `/learn/`
- **THEN** the key is removed and the page says so

### Requirement: P31 Words in one place
Every word of the format's interface SHALL come from `lean/proof/words.json`, with whole sentences and named places to fill. Layout SHALL use logical CSS properties. Displayed Lean SHALL carry `translate="no"` and `dir="ltr"`.

#### Scenario: A word in a template
- **WHEN** the test searches `scripts/proof-*.mjs` for the visible English words of the interface
- **THEN** it finds none outside `words.json` lookups

### Requirement: P32 Data that agrees
For every theorem, the step ids of `lean/explain/<id>.md` and the keys of `steps` in `lean/proof/<id>.json` SHALL be the same set, and the `format` level in the file SHALL not be higher than the level the build computes.

#### Scenario: An orphan
- **WHEN** the JSON has a step key that no `id:` line has
- **THEN** the build stops and names it

#### Scenario: An old file
- **WHEN** a `.md` file has no new lines at all and its JSON says `format: 0`
- **THEN** the page is built with today's words and pictures in the new frame

### Requirement: P33 The carry-over changes nothing
The converter SHALL add only `id:` lines to `lean/explain/*.md` and write level-0 JSON. After it, every theorem page SHALL have the same step texts, the same Lean blocks and the same fragment ids as before.

#### Scenario: The comparison
- **WHEN** the test compares the text content of each step and each Lean block before and after
- **THEN** they are equal for every theorem

### Requirement: P34 Honest wording
Texts of `lean/proof/`, `lean/journey.json` and `lean/art/inventory.json` SHALL pass the rules of `scripts/claims.test.mjs` and the writing rules of `openspec/changes/human-proof-cards/writing.md`. "Checked by the Lean kernel" SHALL appear only on Lean proofs.

#### Scenario: A flow text
- **WHEN** a text about a flow uses one of the phrases that `scripts/claims.test.mjs` forbids, without the name that the test asks for
- **THEN** the test fails

### Requirement: P35 The catalogue of pictures grows by rule
A new picture type SHALL have `needs`, `shows`, `about`, a test with a fixed input and expected numbers, a text alternative written by the build, and colours from the site's variables. The type `factorialPlusOne` SHALL exist.

#### Scenario: factorialPlusOne for n = 5
- **WHEN** the type is drawn with `n: 5`
- **THEN** its description names 120, 121, the factor 11 and, with `show: "remainders"`, the remainder 1 for 2, 3, 4 and 5
