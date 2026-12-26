# Proposal

## Why

People who could help cannot find out what for. The menu item "Needs quick human review!" opens one page of
300 KB that holds the introduction, a guide to Lean, 25 theorems and our limits, joined by jumps inside the page.
A first-time reader has to understand the project before they can find the one thing they could do.

## What Changes

- The menu item becomes **Human Needed**, right after Home, with the number of statements that wait for a reader.
- It opens `/human-needed/`: what we need, what you would do, how long, one button, and a short list of what is
  waiting (sorted by what you need to know) and what is done.
- Each statement gets its own small pages: **1 The claim**, **2 Compare**, **3 Answer**. After that, one page says
  thank you and what happens next. No page jumps, and every page has one main button.
- Three new pieces of data per statement: a level, an estimate of the reading time by a stated rule, and, where
  needed, a sentence that joins the everyday words to the exact claim.
- `/review/` and `/review/#<id>` lead to the new pages. Badges link straight to the statement's own page.

Not changed: what counts as a review (exact text, by hash, recorded by a person), `lean/reviews.json`, the
statements, the proofs, and the GitHub issue form with its fields.

Out of scope: sending or storing answers on this site, accounts, tracking, and a review of the Fermat library or of the judges' test
set. A stranger could not act on either today (`design.md`, section 9).

## Capabilities

### Modified Capabilities
- `lean-progress-board`: adds the Human Needed pages, their data and the way old links are kept.

## Impact

- **Code:** `scripts/site-review.mjs`, `site-lib.mjs`, `site-findings.mjs`, `site-pages.mjs`, `site-evidence.mjs`,
  `build-pages.mjs` and their tests; `site/review.css`; new `site/human.js` and `site/_redirects`.
- **Data:** `lean/review-guide.json`.
- **Text:** `.github/ISSUE_TEMPLATE/statement-review.yml`, `README.md`, `CLAUDE.md`.
- **Generated:** 77 small pages in `site/human-needed/` replace `site/review/index.html`.
