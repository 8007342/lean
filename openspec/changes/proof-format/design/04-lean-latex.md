# 4. Lean and LaTeX on the page

## 4.1 Highlighting

- **Lean**: coloured at build time with Shiki, as today, as classes `h1` … `h6` (never inline styles). Every piece of Lean on a theorem
  page is coloured: statements, proofs, the pieces in "Read it piece by piece", and code inside popups up to 12 lines.
  (Today previews are uncoloured to save bytes. With classes instead of inline styles the cost is small. Budget in 9.2.)
- **LaTeX source**: coloured too, with Shiki's LaTeX grammar: commands, braces, comments. It is source for copying, so it is shown
  exactly as it is in the data.
- **Colour is never the only sign.** Keywords are also bold in forced-colours mode; comments are italic; `sorry` is italic and has the
  word "left out on purpose" beside it in the trusted statement.
- Rendered mathematics stays MathML from Temml with the STIX font, as today.

## 4.2 Folding

"Collapsible everywhere" means: every block of Lean and every block of LaTeX is a `<details>`, so the reader can always close it and
always open it. It does not mean closed.

| Block | At first |
|---|---|
| Display formula (rendered) | Open, and not a fold: it is part of the argument |
| LaTeX source of a formula | Closed |
| Lean statement, definition | **Open** |
| Read it piece by piece | Open in chapters 1 and 2 of the path, closed after |
| Lean proof | Closed, with "✓ Checked by the Lean kernel" and its length on the summary |
| The rest of a long definition; a whole file; a whole Mathlib proof | Closed |

- "Fold all" closes every Lean and LaTeX fold on the page, for a first reading in words and pictures. "Open all" opens every one except
  whole files. Both are remembered in this browser as one setting (`pf.fold`: `"folded"`, `"open"`, or nothing for the table above).
- A link to something inside a closed fold opens it (today's rule: the id is on the first element inside the `<details>`).
- A summary is at least 44 px high and names what it holds: "Lean proof of `third_bounded`, 42 lines".

## 4.3 Copying

- Every block of Lean and of LaTeX source has a button "Copy" at its top right, shown by the script. After a press it says "Copied" for
  two seconds, in a live region. It copies the plain source: no letters of marks, no words of popups.
- Without a script there is no button, and selecting by hand gives the same text: mark letters and the hidden words for screen readers
  have `user-select: none`.
- A Lean statement also has "Copy with imports": the statement with the `import` and `open` lines that it needs, so that it can be
  pasted into an editor. The build takes these lines from the file.

## 4.4 Popup definitions

Today's previews (`plan/proofreading-ux.md`, section 3) stay as built: a real `<button class="ref">` with `popovertarget`, one
`<div popover>` for each target in `#refs`, any number pinned into the side panel. New in this change:

| Kind | Trigger | The popup shows |
|---|---|---|
| Declaration of this project | Its name, in text and **inside displayed Lean** | As today |
| Mathlib theorem or definition | Its name inside displayed Lean, when `lean/graph.json` names it or `refs.json` has it | Name, Mathlib's own description, its statement at our pinned revision, "Summary written for this page" where it is one |
| **Lean sign or word** (`∀ ∃ → ∧ ∨ ¬ ↔ ∣ ∈ ⊆ : := fun let have by sorry theorem def structure` …) | The sign, on its first use in each block of displayed Lean | How to read it aloud, one example, "new at this station" or "met at station n" with a link |
| Term of mathematics, paper | As today | As today |

- **Mouse**: a press opens it. The trigger has a dotted underline and, on hover, a light background and a tooltip that names the target.
  **Opening on hover stays rejected**: it has no equal on a touch screen, covers the line being read, and moves focus.
- **Touch**: a tap opens a sheet from below, at most half the screen high. The tapped line is kept in view.
- **Keyboard**: Tab reaches the trigger, Enter or Space opens, Tab walks inside, Escape closes and returns the focus to the trigger.
- A sign gets a trigger only once in a block, so that code is not a row of buttons. A trigger inside code keeps the colour of its token.
- Readings of signs come from `lean/human/common.json` (`signs`), the one home that the cards use too. A sign in displayed Lean without
  a reading stops the build.

## 4.5 Matching the two sides

- The marks of the cards, unchanged in meaning: a piece of the words or formula and the piece of Lean that says the same get the same
  letter **a**, **b** or **c**.
- **Three signs for each letter, so that none depends on colour:** the letter itself in a small filled box; a background tint; and the
  line under it: **a** solid, **b** dashed, **c** double.
- Pointing at a mark, or moving the focus to it, puts an outline round its partner on the other side. This is CSS (`:has`), and a
  convenience only.
- A screen reader hears "mark a" at the start and "end of a" at the end, on both sides, as on the cards.
- The build refuses: a letter on one side only; marks that overlap; a marked piece of Lean that does not occur exactly once in the block
  shown; more than three letters in a pair.
- The Lean is never copied into the data. A mark names a piece of the real file, and the build stops if the file no longer has it.

## 4.6 Teaching a beginner to read the Lean

1. **Read it piece by piece.** Under a statement: a list of two columns, the piece of Lean left and how to say it right
   (`read` in the data; the look of `.read` in `site/review.css`). The pieces, put together in order, must give back the statement:
   the build checks that nothing is skipped.
2. **New here / met before.** Each station names at most three new ideas (1.3). Their popups say "new at this station". On every later
   page the same popup says where it was met first.
3. **One list of signs on each page**, the fold "What do the signs mean?" of the cards, with only the signs of this page.
4. **Easy to miss**, where Lean differs from what a mathematician expects, with Lean's own evaluation of a tiny example (`common.json`).
5. **A page `/learn/reading-lean/`**: the signs and words of all stations in the order of the path, each with its first station. Built
   from the same data. It is a list to look things up in, not a course.
6. **No Lean in the browser.** The site does not run Lean and does not load an editor. A statement has "Copy with imports". Whether a
   link to the public Lean web editor is added is decision D5.
