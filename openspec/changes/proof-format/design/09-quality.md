# 9. Accessibility, performance, privacy, print, translation, and what must not break

## 9.1 Accessibility

Target: WCAG 2.2, level AA, on every page of the format. The points that this design makes harder than usual:

| Point | Rule |
|---|---|
| Structure | One `h1`. The claim and "The proof, step by step" are `h2`, a step is `h3`, a sub-step `h4`. No level is skipped |
| Step links | `<nav aria-label="Steps of the proof">` with an ordered list of links; the current one has `aria-current="step"`. Not `role="tablist"`: the steps are parts of one document, and all are present without a script |
| View bar | Groups of buttons with a visible label and `aria-pressed`. A change is announced in a polite live region: "Two columns", "One step at a time: step 2 of 7" |
| Focus | Always visible, 2 px, contrast 3. After a step change it is on the heading of the step (`tabindex="-1"`). Nothing takes the focus without a press |
| Targets | At least 44 × 44 px for buttons, summaries and step links; 24 × 24 px for a popup trigger inside a line of text or code, with 24 px of room (WCAG 2.5.8) |
| Marks | Letter, line style and tint; "mark a … end of a" for screen readers on both sides; in forced-colours mode the letter and the line stay |
| Code | `<pre><code>` with `tabindex="0"` when it can scroll, and an accessible name: "Lean statement `exists_prime_ge`" |
| Mathematics | MathML from Temml. The LaTeX source is in the fold, not in an `alt` |
| Small graphs | `role="img"` with a short name, and a description written by the build that gives the numbers: a reader who cannot see the graph gets the same facts |
| Stepped pictures | A `fieldset` with a legend and radio buttons; the sentence of the chosen frame follows in the reading order. Arrow keys change the frame, as radios do |
| Loops | 6.6. A button with the length in its name. The description in a fold beside it. No sound |
| Popups | 4.4. Focus goes in and comes back. A pinned panel is a labelled region that can be closed with one press |
| Colour | Text 4.5 : 1, large text and lines that carry meaning 3 : 1, in light and in dark. No fact by colour alone |
| Reflow and zoom | No sideways scrolling of the page at 320 px, and at 400 % zoom on a desktop. Only tables, code in whole-file folds and wide graphs scroll inside their own box |
| Reduced motion | No transitions; loops as key frames (6.6) |
| Language | `lang="en"` on the page; `lang="lean"` is not a language: code gets `translate="no"` |

Tests: the present page tests, plus an automatic check (axe-core, as a development dependency, run on the built pilot pages) with no
"serious" or "critical" finding; plus a person with a screen reader reads the pilot once (tasks, phase 2).

## 9.2 Performance budgets

Measured on the built page, compressed sizes (brotli) for text, for the longest theorem page of the site.

| What | Budget | Today |
|---|---|---|
| HTML of one theorem page | 160 KB compressed, 1.2 MB raw | not measured in this change; the implementer measures first and reports if the budget cannot hold |
| `site.css` and one new `proof.css` together | 30 KB compressed | |
| `site.js` | **10,240 bytes raw, unchanged** | 8,718 |
| New `proof.js`, loaded with `defer` only on theorem pages and `/learn/` | 6,144 bytes raw | |
| Hero | 250 KB (1600 w), 90 KB (800 w), chosen with `srcset` | as today |
| All pictures fetched before the reader scrolls | hero only | |
| A loop | 0 bytes until "Play"; then at most 900 KB | |
| Fonts | no new font | |
| Requests to other hosts | **0** | 0 |
| Largest Contentful Paint, mid-range phone, slow 4G (Lighthouse's default profile) | under 2.5 s | |
| Layout shift | under 0.05; every picture and video has `width` and `height` | |
| Script work at load | under 50 ms on that profile; no script is needed to read | |

**About `site.js`.** Its limit of 10 KB and the tests that hold it stay. The format's script is a second file, `site/proof.js`, written
by hand, with its own limit of 6,144 bytes and its own test, the same way `human.js` was added. It does: the view bar and its memory;
one step at a time; copy buttons; the path's place; play and pause of loops. Everything else is HTML and CSS.
`site/proof.css` is written by hand too. `CLAUDE.md`, section 3, must name both files among the hand-written ones: that sentence is
part of the tasks.

Inline SVG repeats on a page with many steps. A graph that is used twice on a page is written once and referenced with `<use>`.

## 9.3 Privacy

- No cookie, no account, no analytics, no request to another host, no font or script from elsewhere. As today.
- In the browser only: one `localStorage` key, `pf` (1.7), at most 2 KB, with the place in the path and three view choices. It holds no
  identifier and no time. "Forget my place" removes it. Human Needed keeps its own key and its own rule.
- The site never learns that a reader read, finished or reported anything. A report exists only after the reader submits it on GitHub (5.4).
- A link to GitHub or to a paper has `rel="noopener"` and, where it is a report link, `referrerpolicy="no-referrer"`.
- **Content-Security-Policy.** There is none today: `site/_headers` sets headers only for `/blob/*` and `/fonts/*`. The format adds
  inline SVG and, in the mock-up, a small inline script. In the real pages no script and no style is inline, so that this policy can be
  set for `/*`: `default-src 'none'; script-src 'self'; style-src 'self'; img-src 'self' data:; media-src 'self'; font-src 'self';
  base-uri 'none'; form-action https://github.com; frame-ancestors 'none'`. The Flutter board under `/board/` needs its own, wider line.
  Setting it changes `site/_headers` and can break the board, so it is decision D9 and its own task, tried on the preview first.

## 9.4 Print

- All steps and sub-steps in their order, whatever the view. Open folds print; closed folds do not, except that "Fold all" does not
  count for print: the page prints with the defaults of 4.2.
- Two columns print as two columns on paper that is at least 180 mm wide inside the margins, else as one. A pair is not split over two pages where it fits on one.
- A stepped picture prints all frames, each with its sentence. A loop prints its three key frames and its description.
- Popups: every one that the page links to prints once, at the end, under "Definitions and references", in the order of first use.
- Addresses of links to other pages print after the link text. The view bar, step links, buttons, reports and the menu do not print.
- The first page carries: title, address, date of the build, commit, and "Checked by Lean" or not, in words.

## 9.5 Ready for translation

Nothing is translated in this change. It must not be made harder:

- Every word of the interface comes from one file, `lean/proof/words.json` (as `ui` in `lean/human/common.json` does for the cards), not from templates.
- Text never sits inside a rendered picture (already a rule) and, in small graphs, only as `<text>` that comes from the data.
- Sentences are not built from pieces: "Step {n} of {m}" is one entry with places to fill, not "Step" + n + "of" + m.
- Layout uses logical properties (`margin-inline`, `padding-block`, `inset-inline-start`), so that a right-to-left language needs no new CSS. Lean and formulas stay left-to-right (`dir="ltr"`).
- Dates as ISO or written out with the month as a word. Numbers in running text with a thin space or none, never a comma or a point as thousands sign.
- Ids, addresses and file names stay English and never change with the language.

## 9.6 What must not break

| Thing | Rule |
|---|---|
| Addresses | Every address that works today works after: `/p/<id>/`, and on it `#statement`, `#claim`, `#result`, `#evidence`, `#elsewhere`, `#proof`, `#proof-<n>`, `#decl-…`, `#code-…`, `#lean-…`, `#statement-…`, `#defs-…`, `#refs`, `#check-it`; all pages of `/human-needed/`, `/millennium/`, `/fermat-margin/`, `/centilean/`, `/graph/`, `/problems/`, `/progress/`, `/findings/`, `/blob/`. A test keeps a list of today's addresses (`scripts/addresses.snapshot.json`, taken before the first change) and fails when one is gone |
| Human Needed | Cards, questions, the walk, the form and the stored answers are untouched until the optional last phase. The hashes that a review is tied to are computed exactly as today. A change of looks never changes a hash, and no existing entry of `lean/reviews.json` is touched |
| The trusted statement | The format reads Lean and never writes it. No statement, proof or lock changes |
| Generated files | `site/index.html`, `404.html`, `p/`, `millennium/`, `centilean/`, `problems/`, `blob/` and the new `site/learn/` are written by `scripts/build-pages.mjs` and committed. `node scripts/build-pages.mjs --check` stays the gate |
| `assets/problems.json`, `lean/check-report.json` | Not touched by hand, as today |
| Tests | Every test of today passes unchanged, or is changed in the same commit with the reason in the message. No test is removed to make room |
| `site.js` | Under 10,240 bytes (9.2) |
| Wording | `scripts/claims.test.mjs` is extended to `lean/proof/`, `lean/journey.json`, `lean/art/inventory.json`; `scripts/journal.lua lint` stays clean |
| The board | `/board/` (Flutter) is not part of this change and keeps working |
| Old browsers | Without `popover`, `:has`, container queries or `hidden="until-found"` the page is still readable: one column, all steps, definitions as links to `#refs` |
