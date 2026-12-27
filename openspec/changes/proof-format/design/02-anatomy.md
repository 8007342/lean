# 2. Anatomy of a theorem page and of one step

See the mock-up (`mockup/index.html`) beside this text.

## 2.1 The page, from the top

| # | Block | Address | New or as today |
|---|---|---|---|
| 1 | Main picture (hero) | | As today, from the theme |
| 2 | Group, status chip, title, the result in one or two sentences | | As today |
| 3 | **Station bar**: "Station 1 of 64 · First steps", all stations, next | | New. Always shown: every theorem is a station |
| 4 | **New at this station**: up to three Lean ideas, and "after it you can …" | | New |
| 5 | On this page (links) | | As today, with "The claim" and "Steps" |
| 6 | **View bar**: Columns (One, Two) · Steps (All, One at a time) · Lean and LaTeX (Fold all, Open all) | | New; replaces "Hide the Lean statements" |
| 7 | How far to trust it | `#result` | As today. One new line when there are reports (5.6) |
| 8 | **The claim** | `#statement`, `#claim` | Today's statement block, shown as a pair with marks, a reading piece by piece, a picture, "Easy to miss", the definitions |
| 9 | **The proof, step by step** | `#proof`, `#proof-<n>`, `#proof-<n><letter>` | Today's steps, each in the step format of 2.2 |
| 10 | What you can do now, next station | `#next` | New |
| 11 | How we got here, Made here and elsewhere, The Lean files, Check it yourself | as today | As today |
| 12 | References and definitions | `#refs` | As today, with more kinds of popup (4.4) |

Order matters: what only a person can check comes before what the kernel checked (the rule of `plan/proofreading-ux.md`, kept).

## 2.2 One step

A step is one idea. Its parts come in a fixed order, so that a reader learns once where to look:

| # | Part | Needed | Rule |
|---|---|---|---|
| 1 | **Head**: "Step 3 of 7", title, kind, link to itself | yes | Kinds: `idea`, `definition`, `calculation`, `borrowed` (from Mathlib or another theorem), `cases`, `conclusion`. A word, not a colour |
| 2 | **In one sentence** (`say`) | yes | At most 30 words in at most two sentences. A reader who reads only these lines gets the whole proof |
| 3 | **Picture or small graph** | yes, or `noPicture` with a reason | From the catalogue (2.4). Stands before the long text: it is what the text will explain. In a pair it stands in the left cell, under the marked sentence, so that it is beside the Lean |
| 4 | **With numbers** (`example`) | yes, or `noExample` with a reason | A worked case with real numbers. At most three sentences. The build checks every number that it can (10.4) |
| 5 | **The explanation** | yes | Today's prose. Sentences of at most 25 words. At most 150 words; longer means the step must be split |
| 6 | **The mathematics** | where the step has a formula | The display formula, open. Under it "LaTeX source", closed, highlighted, with a copy button |
| 7 | **The Lean** | where the step has a declaration | The statement, open, highlighted, with marks and popups. "Read it piece by piece", closed after chapter 2 and open before. The proof, closed, with the kernel mark and its length |
| 8 | **Marks** a, b, c | where 6 or 2 and 7 exist | The same letter on a piece of the words or formula and on the piece of Lean that says it. At most three in a step |
| 9 | **Easy to miss** | no | At most two. Yellow, or red "This changes the meaning", exactly as on the cards. It stands directly under the Lean that it is about |
| 10 | **Art or a loop** | no | At most one rendered picture and one loop in a step, and only where `data/art-inventory.json` places it. Never between a formula and its Lean |
| 11 | **This step uses / is used by** | yes | From `lean/graph.json` and the step data: earlier steps, definitions, other theorems of the site, named Mathlib theorems. Each is a popup or a link |
| 12 | **Foot**: back, next, "Report a problem with this step" | yes | 5.1 |

A step without Lean says "No Lean declaration belongs to this step", as today. A step may hide nothing that a person must check.

## 2.3 Interleaving: how often, and which kind

The operator loved the small graphs and examples between the steps. The rule that keeps this from becoming noise:

1. **Every step has one picture and one example with numbers**, or says in the data why not. Today 130 of 385 steps have a figure and none
   has a structured example. So 255 pictures and 385 examples are to be written.
2. **Rhythm.** Reading down a step, a block of text of more than 150 words never stands without a picture, an example, a formula or code
   before or after it. The build measures this.
3. **One picture carries one idea.** If a caption needs "and", it is two pictures.
4. **The picture comes before the words that need it**, and the example directly after the picture. Reason: the reader then holds a
   concrete case while reading the general sentence (worked examples first: `design/08-interference.md`).
5. **Which kind for which idea:**

| The idea is … | Use | Examples in the catalogue |
|---|---|---|
| A set of numbers, a range, who is in and who is out | A number line or dots | `line`, `interval`, `range`, `outside` |
| A sum, a product, a count | Bars or stacked pieces, with the total | `series`, `sup`, `bound`, `smooth` |
| A claim with "for every … there is" | Two rows: the challenge and the answer; stepped by the reader | `oneforall`, `points`, a `motion` |
| An inequality | Two bars or two curves, the smaller visibly smaller, with numbers | `bound`, `profile`, `energy` |
| A limit, growth, decay | A curve with marked values; a `motion` for "watch it settle" | `blowup`, `totals`, `points` |
| A function of space, a flow | Arrows in boxes, tiles | `flow`, `tiles`, `paddle` |
| A shape, a region | The shape to scale | `region`, `zeros`, `shadows`, `cube`, `triangulation` |
| A structure of cases | Boxes: what is claimed, what is not | `implies`, `inside`, `shared` |
| A machine or a procedure | States before and after | `stacks`, `sudoku`, `pairing` |
| What a step rests on | The small local graph of today (`glocal`) | from `lean/graph.json` |
| A process in time that a still picture cannot show | A `motion` (stepped SVG), or a `loop` where the theme has one | 6.6 |
| A feeling, a memory hook, a story | Rendered art, at most one in a step | 6.3 |

6. **Numbers in a picture are computed by the build**, from the Lean on the page or from a function that a test compares with the
   definition. This is today's rule for the cards and it holds for every step picture.
7. **A picture never shows another theorem's example.** No picture is better than one that shows something else (the cards' rule).

## 2.4 Growing the catalogue

The catalogue is `scripts/pictures/*.mjs`: each type is `{ needs, shows, about, draw }`, with a row in the table of
`openspec/changes/human-proof-cards/design.md`, section 4. For the Proof Format:

- **One catalogue for cards and steps.** A step's `picture` is written exactly like a card's. `about` lists the Lean that must stand in the step.
- **A new type is added only when two steps need it**, or when one step cannot be drawn honestly otherwise. The worked example adds one:
  `factorialPlusOne` (`n`, `show`: `value`, `factor`, `remainders`): n! + 1, its smallest factor above 1, and the remainders on division by 2 … n.
- **A stepped picture (`motion`)** is a list of 3 to 6 frames, each an ordinary picture of one type with other numbers, and a sentence for
  each. So a type needs no new code to move. The reader picks the frame. The build draws them all.
- **Every type gets**: a test with a fixed input and the expected numbers; a text alternative written by the build; light and dark through
  the site's colour variables; text of at least 13 px at 320 px wide; a contrast of 4.5 for text and 3 for lines that carry meaning.
- The table of types moves to `plan/pictures.md` when this change is built, with a column "used by" that the build fills in.

## 2.5 Steps as tabs, and steps inside steps

- **The step links.** Above the steps stands a list of links, one for each step, in the look of the "walk" of Human Needed:
  `1 One line from Mathlib · 2 Why it is true`. They are links to `#proof-1`, `#proof-2`. They are not ARIA tabs. Reasons: links work
  without a script, can be copied, and the browser's Back button returns to the step before.
- **Two ways to read**, chosen in the view bar and remembered in this browser:
  - *All*: every step is on the page, one after the other. This is the default, and the only way without a script.
  - *One at a time*: only the step in the address is shown, with "Back" and "Next" at its foot. Each press changes the address
    (`#proof-3`), so Back and Forward walk through the steps, and a shared link opens the same step for everybody.
    The other steps are hidden with `hidden="until-found"` where the browser has it, so that "find in page" still finds them.
- **A proof inside a proof.** A step may have steps of its own: a lemma with its own argument, or the cases of a case split. They are
  shown as a second, smaller row of links inside the step, with letters: `a Build a number · b It is prime · c …`, at the
  addresses `#proof-2a`, `#proof-2b`. In *All* they are all open. In *One at a time* one is shown.
- **Depth.** Two levels of links, no more. A third level is a closed fold "The details of …" inside the sub-step. Reason: three rows
  of tabs are a map that nobody can keep in the head (8.2). A proof that needs more is told in more top steps.
- **Where am I.** The current step link has `aria-current="step"`, a thick border and bold text. The heading of a step says
  "Step 2 of 7". A sub-step says "2c".
- **Focus.** After a press on a step link, "Back" or "Next", the focus goes to the heading of the step shown, without smooth scrolling.
- **Old addresses.** `#proof-<n>` means today what it will mean: step n of `lean/explain/<id>.md`. A step keeps its number when steps
  are added below it; a new step between two old ones is a sub-step, or the build wants a line in `lean/proof/moved.json` that sends
  the old address on. `#decl-…`, `#code-…`, `#lean-…`, `#statement-…`, `#defs-…`, `#refs`, `#result`, `#evidence`, `#elsewhere`, `#check-it` stay.
- **Without JavaScript**: everything is on the page and open as in *All*; the step links jump; the stepped pictures still step (they are
  radio buttons); popups open (they are `popover`); folds fold. Missing: *One at a time*, copy buttons, pin, the remembered choices.
- **Printing**: all steps and sub-steps in order, whatever the view was; open blocks print, closed ones do not, as today; every frame of
  a stepped picture prints with its sentence; a loop prints its key frames; the view bar, step links, report links and buttons do not print.
