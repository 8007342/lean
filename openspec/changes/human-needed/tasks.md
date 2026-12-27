# Tasks

Copy: `design.md` section 5, word for word. Do them in order; the build runs again after group 3.

## 1. Data

- [x] 1.1 `lean/review-guide.json`: add `levels`, `reading`, a `level` for each of the 25 entries (table in design section 4) and `bridge` for `fermat-right-triangle`; extend `about` (AI chose the levels, by which rule); `contact` (null) and `title` for the example
- [x] 1.2 The same file: the text edits of design section 4 ("Edits to existing texts") and section 6 A (`words`, `weak`, the reading of `p.Prime` and question 2 of `example-exists-prime-ge`)
- [x] 1.3 `scripts/review.test.mjs`: every entry has a known level; `bridge`, if there, is not empty; no question says "this page" or "on the page"

## 2. Pages

- [x] 2.1 `scripts/site-review.mjs`: export `minutes(words, lines)` by the rule, and test it with 377 words and 7 lines (10) and with an exact multiple (500 words, 0 lines: 5)
- [x] 2.2 Export `order(f)`: waiting by level then guide order, and done by date. Test it with the `fake()` data: none read, one read, hash changed, all read
- [x] 2.3 Replace `reviewPage` by `humanPages(colour)`, which returns a list of `[path, html]`: landing, three pages per statement, thanks. Reuse `lean()`, `versionOf()`, `issueUrl()`, `inline()`. An unknown level stops the build and names the entry
- [x] 2.4 `plainText()`: address `https://lean.tlatoani.net/human-needed/<id>/`; `reviewBadge()`: new text and address
- [x] 2.5 `scripts/build-pages.mjs`: write the pages; in `GENERATED` replace `site/review` by `site/human-needed`; delete `site/review/` with `git rm -r`; in `set({ pages })` replace `/review/`
- [x] 2.6 `scripts/site-lib.mjs`: `EXTRA` with `['/human-needed/', 'Human Needed']` first; small line from the count of `reviewCount()`, passed in through `set()`; `aria-current="true"` on pages below
- [x] 2.7 `site/review.css`: landing groups, steps, two-column pieces that stack below 40rem, full-width button below 40rem, `.wait a:visited`; remove the rules nobody uses. `site/site.css`: the menu's current look also for `aria-current=true`
- [x] 2.8 `site/human.js` (under 4 KB): on the landing page replace `#<id>` by the statement's address; on step 3 show the answer fields, write the choices into the GitHub address (below 4,000 characters, with a notice when the text is cut) and into the text to copy, and serve "Copy the text"

## 3. The rest of the site

- [x] 3.1 `site/_redirects`: the three lines of design section 7
- [x] 3.2 `scripts/site-findings.mjs` (`reviewHref`, `reviewCall`), `scripts/site-pages.mjs` (ways in), `scripts/site-evidence.mjs` (comment and fallback address)
- [x] 3.3 `.github/ISSUE_TEMPLATE/statement-review.yml`: `description` and the comment at the top; ids unchanged
- [x] 3.4 `README.md`: the paragraph of design section 5
- [x] 3.4b `CLAUDE.md` section 3: "`human-needed/` comes from `lean/review-guide.json`" instead of `review/`, and `human.js` and `_redirects` in the list of files written by hand
- [x] 3.5 `node scripts/build-pages.mjs`; commit the generated pages

## 4. Tests

- [x] 4.1 `scripts/review.test.mjs`, over all built Human Needed pages: one `btn go` in `<main>`; no `href="#…"` in `<main>`; one `h1`; "All statements" and three steps on item pages; no `<form` or `mailto:` in `<main>`, and `<input` and `<textarea` only on step 3, inside `hidden` parts; page below 80 KB; nothing matches `/✓|breakthrough/i`
- [x] 4.2 Landing: at most 120 words up to the count and 400 visible words in all; the honest facts are there; each checked statement is listed once with its id; one group open
- [x] 4.3 Step 2: pieces joined are the whole statement; all definitions and traps stand outside `<details>`. Step 3: keep the present tests of the GitHub link (fields, hash, length below 6,000) for each statement; "What you send is public" stands before the button
- [x] 4.4 The old rule against "N minutes" becomes: every number of minutes stands in a sentence with "about" and is the computed one
- [x] 4.5 `scripts/build-pages.test.mjs`: menu order Home, Human Needed, Findings, Map; the small line for none and for all read. `evidence.test.mjs` and `findings.test.mjs`: new address
- [x] 4.6 No file in `site/` links to `/review/` except `_redirects`; `site/human.js` below 4 KB, `site/site.js` below 10 KB
- [x] 4.8 `site/human.js` run on a small stand-in for the page: choices reach the address and the text, a long text is cut only in the address and announced, nothing is sent or stored, an old `#<id>` moves on
- [x] 4.7 All gates of `CLAUDE.md` section 2 (2026-12-26, on the merged tree: all pass, with a full kernel check of 25 of 25)

## 5. By eye and by reader

- [x] 5.1 `npx wrangler dev` on `build/site`: `/review`, `/review/` and `/review/#mertens-third` lead to the new pages; the answer page seen with and without JavaScript (2026-12-26)
- [x] 5.2 Look at landing, the example, `erdos-889-v0-gt-1` and `ns-clay-definitions` at 320, 390 and 1280 px, light and dark, by keyboard alone (2026-12-26, by an AI; findings and what was not covered: design section 14)
- [ ] 5.3 Cold-reader test (design section 10) by somebody who has not read this change; correct the copy here first, then in the code
- [ ] 5.4 Operator: the three questions of design section 12
- [ ] 5.5 Archive this change, so that `openspec/specs/lean-progress-board/spec.md` holds the requirements

## 6. Fixes from the check (design section 14)

- [x] 6.1 Answers survive a step back, in this tab only; tests for keeping, clearing and refused storage
- [x] 6.2 Line breaks of the source in every piece; test on all statements
- [x] 6.3 Only the signs that occur; definitions in the fold of step 3
- [x] 6.4 Formula label, long formulas, lone punctuation
- [x] 6.5 Contrast of Lean colours; the live copy label
- [x] 6.6 Build, all gates, and a look at the example, `erdos-889-v0-gt-1` and `ns-clay-definitions` at 320 and 1280 px
- [x] 6.7 `ns-square-blowup`: the formula let u tend to infinity even when T < 1/a; now the limit is about a/(1-at) only, as in the Lean
- [x] 6.8 The browser's own Back button from the thanks page may show the old answers (page kept in memory): clear them there too, but not when
  the browser refuses storage; with a test
- [x] 6.9 Words such as `with` and `from` inside indented Lean comments are coloured as code
- [x] 6.10 The corrections of `research/lean/words-audit.md` (Antigravity; the three discrepancies checked against the Lean by Claude): `ns-clay-definitions`
  (no force and pressure 0 in (2), dimension 3 in (3), t ≥ 0 in the definition), `erdos-889-v0-gt-1` (n + k = 0 has no prime factors in Lean),
  `polya-vinogradov` (M, N natural numbers in the formula), and the small notes on `fermat-right-triangle`, `smooth-extension`, `ns-square-blowup`
- [x] 6.11 The menu names only the theorems of the page's own group; the others are links to `/problems/`, which a script opens in place. Search finds all.
  Test: a page does not grow with the theorems of other groups
