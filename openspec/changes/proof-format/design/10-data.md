# 10. Data formats

Rule above all: **extend what is there.** Prose stays where it is. Lean is never copied into data. One new folder, `lean/proof/`.

## 10.1 The files

| File | Today | In the Proof Format |
|---|---|---|
| `lean/explain/<id>.md` | Prose: `## ` steps, `lean:`, `figure:` lines | The same, with more lines for a step and `### ` sub-steps (10.2). An old file is valid as it is |
| `lean/proof/<id>.json` | | **New.** What prose cannot carry: marks, readings, pictures with numbers, warnings, art and motion of each step (10.3) |
| `lean/proof/words.json` | | **New.** Every word of the interface (9.5) |
| `lean/proof/mathlib/<Name>.lean.txt` | | **New.** The text of a Mathlib declaration that a page shows, at the pinned revision, with its licence line (10.5) |
| `lean/proof/moved.json` | | **New**, empty at first. Old step addresses that moved (2.5) |
| `lean/human/<id>.json`, `common.json`, `examples.json` | Cards of Human Needed | Unchanged. The claim of a theorem page shows the same cards without the questions. `common.json` gets the new sign readings and the trap `divides-bar` |
| `lean/explain/refs.json` | Popups | Unchanged format; new entries of the kind `sign` come from `common.json`, not from here |
| `lean/themes.json` | Group, order, motif, accents, card | Unchanged |
| `lean/art/inventory.json` | | **New**: `data/art-inventory.json` of this change, moved. Themes and every picture (section 7) |
| `lean/art/pictures.json` | The chosen pictures | Unchanged format; one more field for each picture: `item` (theme and item id of the inventory) |
| `lean/journey.json` | | **New**: `data/journey.json` of this change, moved |
| `lean/reports.json` | | **New**, kept by a person (5.6). Starts as `{ "reports": [] }` |
| `lean/graph.json` | What rests on what | Unchanged. Source of "uses / used by" and of Mathlib revisions and lines |
| `.github/ISSUE_TEMPLATE/statement-mismatch.yml`, `page-problem.yml` | | **New**: `data/issue-templates/` of this change |

## 10.2 `lean/explain/<id>.md`, extended

Directly under a `## ` or `### ` heading, before the first empty line, these lines may stand, each at most once:

| Line | Meaning | Needed at level 1 |
|---|---|---|
| `id: <slug>` | The key of this step in `lean/proof/<id>.json`. Lower-case letters, digits, `-`. Unique in the file | yes |
| `kind: <word>`, one of `idea`, `definition`, `calculation`, `borrowed`, `cases`, `conclusion` | The word in the head of the step | yes |
| `say: <text>` | The step in one sentence (2.2) | yes |
| `example: <text>` | "With numbers" (2.2). Inline mathematics allowed | yes, or `noExample` in the JSON |
| `lean: <names>` | As today | |
| `figure: <name>` | As today. A `picture` in the JSON for the same step wins, and the build then warns that the figure line can go | |

- `### ` under a `## ` is a sub-step, shown with a letter in file order (`a`, `b`, …; at most 8). `#### ` is not allowed: use a fold in the JSON.
- The order of `## ` headings gives the step numbers, as today. **So the number of a step is its place in this file**, and `#proof-<n>` keeps its meaning as long as nothing is put before it.
- Everything after the first empty line is the explanation, as today, with today's marks (`[[ref]]`, `$…$`, `` `code` ``).
- Complete example: `data/example/example-exists-prime-ge.md`.

## 10.3 `lean/proof/<id>.json`

```
{
  "id": "<problem id>",
  "format": 0 | 1 | 2 | 3,              the level reached (10.6); the build checks it and does not trust it
  "theme": "<theme id>",                 normally the same as id
  "top":   { "art": "<item id>" },
  "claim": {
    "cards":  "human",                   show the cards of lean/human/<id>.json, without questions
    "read":   [ { "lean": "<piece>", "says": "<how to say it>" }, … ],
    "motion": { "item": "<item id>", "label": "…", "frames": [ { "name", "picture": {…}, "says" }, … 3 to 6 ] },
    "art":    [ "<item id>", … ],        scenes, in order
    "loop":   "<item id>"
  },
  "steps": {
    "<step id>": {
      "lean":   { "from": "<declaration>" | "mathlib:<Name>", "file": "Statements" | "Proofs" | "Defs",
                  "mark": { "a": "<exact piece>", "b": "…", "c": "…" } },
      "math":   "text with [[a|…]] [[b|…]] and $…$",
      "latex":  "<display formula>",     optional; shown rendered, with its source in a fold
      "read":   [ { "lean", "says" }, … ],
      "picture": { "type": "<catalogue type>", … }   |   "noPicture": "<reason>",
      "noExample": "<reason>",           only if the .md has no example: line
      "table":  { "head": […], "rows": [[…], …], "computed": true },
      "miss":   [ { "common": "<id in common.json>" | "text": "…", "words": "<exact piece>", "here": "…", "changes": true? }, … at most 2 ],
      "art":    [ "<item id>" ],  "loop": "<item id>",  "motion": { … as above … },
      "borrowed": { "name": "<Mathlib name or problem id>", "shownIn": "<step id>" },
      "fold":   [ { "title": "The details of …", "text": "…", "lean": {…} } ],
      "steps":  { "<sub-step id>": { … the same fields, without "steps" … } }
    }
  }
}
```

Rules that the build enforces (each is a requirement in the spec):

- Every key of `steps` is an `id:` of the `.md`, and every `id:` of the `.md` at level 1 or more has a key. No orphan on either side.
- `mark` pieces occur **exactly once** in the block named by `from`; letters in `math` and in `mark` are the same set; at most three.
- `read` pieces, in order, cover the block from its first to its last character, with only white space between them.
  (In the claim of the example the pieces are the signature; the doc comment is not part of the block.)
- `picture` is checked by its type: `needs` are there, and every name in `about` stands in the Lean of the step.
- Numbers: a `table` with `"computed": true` is recomputed by a function named for the picture type and must agree. Numbers in
  `example:` lines of the pilot pages are listed in `lean/proof/checks.json` with the expression that gives them
  (`{ "id": "…", "step": "build", "says": "5! + 1 = 121", "check": "fact(5)+1 == 121" }`), evaluated by the test with whole-number
  arithmetic only. An `example:` line with digits and no entry is a warning at level 1 and an error at level 2.
- Every `art`, `loop` and `motion.item` names an item of the theme in the inventory whose `where` is this step. An item with the
  status `missing` renders nothing on the real page (no placeholder is published) and is counted.
- A text obeys the writing rules of `openspec/changes/human-proof-cards/writing.md` and, for flows, `scripts/claims.test.mjs`.

## 10.4 The inventory and the journey

- `lean/art/inventory.json`: schema `data/art-inventory.schema.json`. Tests: valid against the schema; a theme for every problem and
  the reverse (1.9); the rule of distance (7.4); every item with the status `exists` has a line in `lean/art/pictures.json` and files
  in `site/art/`; every picture in `pictures.json` has an item; `stepPictures` agrees with a fresh count.
- `lean/journey.json`: every problem in exactly one chapter; `meets` at most three for a station; every idea in `meets` has a popup of
  the kind `sign` or `term`; `can` is one sentence; landmarks name pages that exist; minutes are whole numbers from 5 to 45.
- The counts on `/progress/` (pictures that exist, to remake, missing; by kind) are computed from the inventory, never typed.

## 10.5 Lean from Mathlib on our pages

A step may show a Mathlib declaration (`"from": "mathlib:<Name>"`). Its text is the committed file
`lean/proof/mathlib/<Name>.lean.txt`: a header of three comment lines (module, lines, Mathlib revision; "Apache 2.0, the Mathlib
contributors", with the authors named in the file's own header) and then the declaration, unchanged. Reasons: the site must build
without Lean installed, and a quotation must be exact.

- Module, first and last line come from `mathlibTheorems` in `lean/graph.json` where the name is there; else they are written in the header.
- `lua scripts/check_proofs.lua` (or a small test beside it), when `lean/.lake` is there, compares each snapshot with the real file at
  those lines and fails on a difference. After a Mathlib bump the snapshots are taken again by a script, and marks that no longer fit stop the build.
- The page says above such a block: "From Mathlib, not written here", with the names of the file's authors and a link to the file at the pinned revision.
- Example: `data/example/Nat.exists_infinite_primes.lean.txt`.

## 10.6 Carrying over the theorems of the board

Four levels, so that every phase can be released:

| Level | A theorem has | Its page |
|---|---|---|
| 0 | `lean/proof/<id>.json` with `format: 0`, made by the converter: `claim.cards: "human"`, an id for every step, `figure:` lines kept | The new frame (station bar, view bar, step links, pairs where a card has marks, report links). Words and pictures as today |
| 1 | Every step: `kind`, `say`, an example or a reason, a picture or a reason, marks and `read` where it has Lean; the claim: `read`, a `motion` | The full step format, without new rendered art |
| 2 | Hero and scenes of the inventory exist, chosen, with provenance; the distance check of its family is recorded | With its art |
| 3 | The loop, where the inventory has one | Complete |

- **The converter** (`scripts/proof-convert.mjs`, run once and then removed from the gates): for each `lean/explain/<id>.md` it adds an
  `id:` line to every step (a slug of the title) and writes the level-0 JSON. It changes no other character of the `.md`. A test
  confirms that every page built at level 0 has the same step texts, the same Lean blocks and the same addresses as before.
- Levels 1 to 3 are written by hand (people or agents), family by family (tasks). The build computes the level of each page, shows it
  on `/progress/` as "Proof Format: 12 of 47 complete", and fails only when a file claims a higher level than it has.
- A theorem added later starts at level 1 at least: the new-theorem test (1.9) asks for it.
