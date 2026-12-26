# Human Proof cards: one question, with everything it needs

## Why

The operator, on 2026-12-26, about `/human-needed/erdos-889-v0-gt-1/answer/`: the three steps work, and the explanations of the Lean signs and
"Easy to miss" are what readers were lacking. But the questions come after the explanations, and a reader does not keep that context. By question
3 they must remember what `range k` was on the page before.

A Lean check says that a proof is right. It cannot say that the statement means what we think. A person must close that gap, and nobody gives
them a good tool for it. This **Human Proof layer** is what this project adds; being the first to prove a given theorem matters less.

## What changes

- Step 3 becomes a walk through **cards**, one page each. A card asks one thing: *does THIS (mathematics) mean THIS (Lean)?*
- Each card holds all that its question needs: the two sides, the pinned definitions in full, the signs that occur, a picture of the idea,
  and the warnings that matter for this very piece, yellow or red.
- The cards go from small to whole: first each definition, then each piece of the statement, then the whole claim.
- An answer opens the next card. "No" and "not sure" count as much as "yes", and never end in a dead end.
- The fold "What do the signs mean?" and the definitions are also there, closed, on steps 1 and 2.
- The data of the cards is one file for each theorem, `lean/human/<id>.json`, so that several people and agents can write at once.

## Impact

Pages `/human-needed/<id>/answer/…`, `scripts/site-review.mjs`, `site/human.js`, `site/site.css`, new `lean/human/`, `scripts/human-cards.mjs`.
`lean/reviews.json` stays as it is: only a person adds to it.
