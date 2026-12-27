# The Proof Format: every proof easy to read, with pictures, Lean and LaTeX side by side

## Why

The pages of Human Needed show a statement piece by piece: a small picture, an example with numbers, the mathematics and the Lean
with matching marks, and a warning where a reader could slip. The operator, on 2026-12-27, asked for this on every proof:

> Those pretty pages we made for the proofs that need review, we're going to have to apply to all other proofs :) make them easy to
> read, create a large SPEC with the requirements for a standardized Proof Format for our display pages, then I'll have another agent
> in another forge in another host implement it ;) […] I loved the interleaving of small graphs and examples between steps, that's
> fantastic, elaborate on that. Collapsible LEAN and LaTeX everywhere for the math nerds :) with the popup definitions, make sure to
> add syntax highlight wherever relevant that was fantastic, matching math blocks to their lean counterparts. We should even explore a
> two column approach (with a toggle on top, double column for desktop/landscape, single column for mobile friendly) interleaving our
> pretty graphs for explanations. We should also leverage the multiple steps, nesting proofs into their own tabbed sections, for
> readers to navigate back and forth through the multiple steps of a proof, each step with its own simple explanation. Just like the
> sections with "Needs Human Reader" let's add some sections to file bugs, similarly with GitHub issues, we might need a template for
> that as well. "This statement does not match", and an optional proposed fix to consider the issue a stronger filing. These should be
> optional for the proofs considered already correct so likely a more discrete button for filing bugs, but make sure it's present.
> Include animations as requirement wherever needed […] we want pretty art as well, so make sure to have requirements of a few art
> images here and there to go through the full ComfyUI Pipeline and Studio […] For each proof please make a "Theme" for the artwork,
> so the images throughout the proof remain consistent of Tlatoāni and Mācron outfit, environment, tools, interactions […] specify in
> there which Proofs are missing artwork. […] we might also help others learn LEAN :D so our base examples are important to explain
> as well […] users shall be protected from cognitive interference, similar images follow the same proofs […] design from the UX
> journey as well of a user who's arriving into the lean.tlatoani.net page for the first time ever because someone told them this was
> a fantastic place to learn LEAN and how it works :D so we shall take them from Prime larger than N, by the hand, all the way to
> Navier Stokes, Fermats, Riehmann, and P vs NP ;)

Today a theorem page tells its proof in steps of prose. 113 of 358 steps have a small graph, none has a worked example as data, the Lean
of a step is not matched to the words, 41 of 62 theorem pages have no rendered picture, and nothing leads a newcomer from one theorem to the next.

## For whom

First, a person who arrives for the first time, was told that this is a good place to learn Lean, and knows school mathematics.
Then: a mathematician new to Lean; a Lean user; a proof reader; a person on a phone; a person with a screen reader; a person who prints.
Their journeys are in `design/01-journey.md`. Only a person counts as a reader.

## What changes

- **One format for every theorem page** (`/p/<id>/`): a fixed anatomy for the claim and for each step. Each step has one simple
  sentence, a small graph, an example with numbers, the explanation, and the mathematics beside its Lean with matching marks.
- **Steps to walk through**: step links at the top, back and next at each step, an address for every step, sub-steps for a proof
  inside a proof. All steps stay on the page; "one at a time" is a choice.
- **One or two columns**, with a toggle at the top: two on a desktop and in landscape, one on a phone.
- **Lean and LaTeX fold everywhere**, are highlighted, can be copied, and open popup definitions, also for the signs of Lean.
- **A guided path `/learn/`** from "a prime at least n" through every theorem of the board to four honest landmarks: Fermat's Last
  Theorem, the Riemann hypothesis, Navier–Stokes, P versus NP. It teaches up to three Lean ideas at each station.
- **A quiet "Report a problem" link** at the claim and at every step, with two GitHub issue forms. The first kind is "This statement
  does not match". A proposed fix is optional and makes a report stronger.
- **A theme for each theorem**: place, light, outfit, tools and one object, the same in every picture of that proof and different from
  every other proof; with a test.
- **Art and animation as requirements**: for each theorem the list of pictures and animations, each with what must be true in it, and
  whether it exists, must be remade or is missing (`data/art-inventory.json`). Rendered art goes through the Blender and ComfyUI
  pipeline and the operator's choice. Stepped pictures and twelve rendered loops show what a still picture cannot.
- **Rules that protect the reader** from mixing things up, each with its reason.
- **A rule for growth**: a new theorem brings a station, a theme and its art rows, or a test fails. No count of theorems is typed anywhere.

## What stays

- Every address of today. The trusted statements, the proofs, the locks, the hashes and `lean/reviews.json`.
- Human Needed: its pages, cards, questions and form. This change reuses its cards, marks, pictures and words.
- The rule "what only a person can check is open; what the kernel checked is closed".
- The claims rules: nothing here says or hints that a Millennium problem is settled by this project. Landmarks use the words of `lean/programme.json`.
- The credits policy of `plan/prior-art.md`.
- No account, no cookie, no tracking, no request to another host. Everything is readable without a script.
- `site.js` under 10 KB. Generated files stay generated. Local models only for art, no text in rendered art.

## What this change is, and is not

It is documents, data and one mock-up: `design.md` with eleven design files, four specs, `tasks.md`, `data/` and `mockup/index.html`.
It changes no Lean, no page, no script and no generated file, and it makes no picture. Another agent builds it, phase by phase.

It replaces the part of `proof-shows` that is not built (two views, story and record) with paired rows; see `design.md`, section 3.

## Impact

When built: `scripts/build-pages.mjs`, `scripts/proof-page.mjs`, `scripts/pictures/`, new `scripts/proof-*.mjs`; new `site/proof.css`,
`site/proof.js`, `site/learn/`; `lean/explain/*.md` (more lines), new `lean/proof/`, `lean/journey.json`, `lean/art/inventory.json`,
`lean/reports.json`; `lean/human/common.json` (more signs); `.github/ISSUE_TEMPLATE/` (two forms); `CLAUDE.md` (the list of hand-written
files, and the needs of a new theorem); `site/art/` (about 137 pictures and 12 loops, over many GPU windows).
Twelve decisions wait for the operator or have a default: `design.md`, section 5.
