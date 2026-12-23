# Proof pages for proof-readers: design

Status: built 2026-12-21 in `scripts/proof-page.mjs`, `site/site.css` and `site/site.js`. Scope: `/p/<id>/` pages.
Tried in Chromium at 360 px and 1280 px, light and dark. Not tried: Firefox, Safari, a screen reader, print preview.
Built differently from the text below: a marked phrase also has a tooltip (`title`) that names its target; code
colours are classes, not inline styles; a preview of a declaration lists the definitions it uses. Since then
(the operator's request): any number of previews can be pinned. They move into one panel, on the right from 48rem and at the
bottom below that. The newest is open and the others are folded; this replaces "one at a time" below.

**Room on the page (2026-12-23).** Two CSS variables on `:root` keep room beside the text: `--side` for the menu, which
stays open as a sidebar from 80rem, and `--dock` for the pinned panel. The body, the top bar and the previews all use them,
so a preview is placed between the two and never over them; it opens on the side of the phrase, above or below, that has more
room. The panel is 30 % of the window, from 16rem to 25rem. The reader can drag its left edge, or focus it and
use the left and right arrow keys; the text keeps at least 28rem where the window allows it. The width is not remembered. When the panel opens, the script
keeps the pinned phrase at the same height. A browser without `::details-content` keeps the menu behind its button.

**The menu.** Groups follow the mathematics, and `order` in `lean/themes.json` gives the order inside a group. A
heading says how many of its theorems are checked. Four marks show the steps to trust: statement in Lean, proof
without gaps, kernel replay, statement read by a person. The words beside them say the same. No step is a measure
of difficulty, and a Millennium problem has no marks.

The reader is a mathematician, often new to Lean, who checks two things: does the prose argument hold, and does
each Lean statement say what the prose claims. One rule settles most choices here:

> **What only a person can check is open. What the kernel checked is closed.**

So Lean statements and definitions are open, next to the prose they belong to. Lean proofs are closed.

## 1. Reading flow

1. Problem, trust list and "elsewhere": as today.
2. **The proof, explained** (`#proof`): the note, the introduction, then a block **The claim in Lean**: the locked
   statement and the definitions it uses. A reader who disagrees here need not read further.
3. The numbered steps. Each has its prose, formulas and figure, then its own Lean declarations.
4. **The Lean files** (`#lean`, new heading, same id): one closed entry per file, for everything the steps do not
   show. "Check it yourself" stays below it.
5. The timeline: as today, but its Lean links open previews.
6. `#refs`: holds the previews. Invisible on screen; printed as a reference list.

**One home per declaration.** Its full, coloured code is on the page once. The home is the first step whose `lean:`
line names it; for `Defs/` it is the claim block; for all others it is the file entry in `#lean`. Everywhere else the
declaration is a trigger for its preview. The locked statement is the one exception: the final theorem appears in the
claim block (from `Statements/`) and again in the last step (from `Proofs/`).

## 2. Anatomy of one step

| Part | Default | Why |
|---|---|---|
| Title, prose, figure | always visible | The argument |
| Display formula | always visible | The argument |
| LaTeX source, under each display formula | closed | For copying or checking the typesetting |
| Lean statement, with its docstring and attributes | **open** `<details>` | A person must compare it with the prose |
| "Definitions in this statement" (triggers) | visible inside the statement block | Needed to read the statement |
| Lean proof | closed `<details>` in the statement block | The kernel checks it |
| "The proof uses" (triggers) | inside the closed proof | Matters only to a reader of the proof |

- **Label above the declarations of a step:** "In Lean. Compare with the text above." A step without a `lean:` line
  says "No Lean declaration belongs to this step."
- **Marks.** `✓ Checked by the Lean kernel` goes on the summary of the *proof*, never on a step, a statement or a
  definition, so it cannot seem to approve the prose or the match. Pages at another level show today's pending or
  not-accepted text there. File summaries in `#lean` keep the mark they have today.
- **Note at the top** (extends today's note): "Lean checks proofs. It does not check this text, or that a Lean
  statement says what the text says. Please compare the two."
- **Definitions** have no proof: show them whole. If one is longer than 12 lines (`cert33`: 68, `cert42`: 84), show
  the lines up to the first one ending in `:=`, and put the rest in a closed `<details>`: "The rest of this
  definition, 67 lines". Over 40 lines, ship that rest without colouring and say so: this saves about 150 KB.
- **Context.** If the file has a `variable` line before the declaration, show it as the first line of the statement
  block, class `ctx`. Only 1084 has one, but there `n` is unexplained without it.
- **File notes.** A lemma file's header comment often holds a paper proof. The proof block ends with "Notes in the
  file", a link to `#lean-<File>`.
- **Repeats.** If a later step names a declaration again, show one line: its trigger and "shown in full in step 2".

The control "Hide the Lean statements" / "Show the Lean statements" (script only) sits above step 1. It closes or
opens every `details.decl` in `#proof`, for a first reading of the prose alone. It is not remembered.

**Shortest and longest cases.** `example-exists-prime-ge` has Lean but no explanation: the claim block still
appears, and the proof's home is its file entry, which is open, as today. `mathlib-sperner` has no module: no claim
block, no previews, page as today. Of the 50 declarations of 835, 13 live in steps, 1 definition and its notation in the
claim block, and the rest (21 of them in `Checker.lean`) in closed file entries.

## 3. The preview

**Element.** One `<div popover class="pv">` per target, all in `<section id="refs">` at the end of `<main>`. The
trigger is `<button type="button" class="ref" popovertarget="…">` in the sentence. The browser supplies opening,
closing, Escape, `aria-expanded`, tab order and nesting. Any number of triggers share one preview, so its text ships
once. A popover does not show inside a closed `<details>` or a `display:none` parent; hence the section of its own.

- **Opens** by click, tap, Enter or Space. Not by hover (section 11).
- **Closes** by Escape, a click outside, its Close button, or its trigger. Escape and Close return focus to the
  trigger. Following a link to a place on the same page also closes it (script).
- **Nests.** Preview text may hold triggers. A preview opened from inside another keeps the first open; Escape
  closes the newest first. No depth limit; cycles are harmless.
- **Pins** (script only; the button is `hidden` until the script shows it). Pin keeps a preview open while the
  reader scrolls and compares. One at a time: pinning another closes the first. The script sets
  `popover="manual"`, adds class `pinned`, calls `showPopover()` again (changing the attribute closes it) and puts
  focus back on the Pin button. On close it restores `popover="auto"` and removes the class. Escape closes a pinned
  preview only when no unpinned one is open.
- **Desktop, 48rem and wider:** below the phrase, aligned to its start, flipping where there is no room; at most
  34rem wide and 60vh high, scrolling inside. CSS anchor positioning does this: a `popovertarget` button is the
  implicit anchor. Pinned: docked at the bottom right, beside the text where the window is wide enough.
- **Phone, and any browser without anchor positioning:** a sheet across the bottom, at most 50dvh high; pinned,
  35dvh, with bottom padding on `body` so the page end stays reachable. If the sheet would cover the tapped phrase,
  the script scrolls the page just enough to show it.
- **Without JavaScript:** all of the above except Pin, the scroll nudge, and closing on a same-page link.
- **In a browser without popover:** the previews are plain text at the end of the page, a readable reference list.

### What it shows

| Target | Id | Content, in order |
|---|---|---|
| Declaration here | `pv-decl-<name>` | "Lean definition" or "Lean lemma, proved here"; name; docstring, if any; statement (or definition up to 12 lines) as plain, uncoloured code; link "Full code, in step 2" or "Full code, in Checker.lean" |
| `term` | `pv-ref-<id>` | "Term"; label; text |
| `mathlib` | `pv-ref-<id>` | "In Mathlib"; label; Mathlib name (`decl`) in code; `lean` if present; text; link "Mathlib documentation" |
| `paper` | `pv-ref-<id>` | "Paper or source"; label; `where` if present; text; link "Open the source on github.com" |

"proved here" appears only at level `kernel-checked`; otherwise "Lean lemma". External links open a new tab and say
so. `mathlib` and `paper` previews end with "Summary written for this page, not a quotation." A paper without a `url`
(Erdős and Selfridge 1967) shows "No link available". Ship only the entries a page reaches, following links inside
`text`.

### Reference data

`lean/explain/refs.json` works as it stands. Its `text` goes through `prose()`, so it may hold maths and triggers. In
it, `decl` is a *Mathlib* name, never one of ours: ours are marked `(lean:…)`. Two optional fields to add; the page
must work without them:

- `where` (paper): theorem, section or page. A proof-reader cannot check "see the paper" without it.
- `lean` (mathlib): the exact Mathlib statement, copied at our pinned revision. The linked documentation follows the
  newest Mathlib and may differ.

Limits enforced by the build: a marked phrase is at most 44 characters, because a button moves to the next line
whole (today's longest is 42). No marks in step titles. An unknown `ref:` or `lean:` target stops the build.

## 4. Links into the page

| Address | Goes to |
|---|---|
| `#proof-3` | Step 3. (`#step-…` is taken by the timeline.) |
| `#decl-<name>` | The declaration's home. `<name>` is the short name used in `lean:` lines, e.g. `infinite` |
| `#code-<name>` | The same, with its proof opened |
| `#lean-<File>`, `#statement-<Module>`, `#defs-<File>` | Old addresses: the file entry, the claim, the definitions |

**The id goes on the first element *inside* the `<details>`, not on the `<details>`.** Browsers open closed
ancestors of a link target, but not a target that is itself closed. So these links open the right block without a
script. Older browsers get the same from the script, on load, on `hashchange` and on a click on a same-page link
(which covers clicking the same link twice).

- **In the text and the timeline**, a Lean name is a trigger, not a link. The reader sees the statement in place
  and goes to the full code only by choice, with Back to return.
- **From another page:** `/p/erdos-835/#decl-refute_sound` opens `Checker.lean` in `#lean` and scrolls to the lemma.
- `html{scroll-padding-top:4rem}` keeps targets clear of the sticky bar (today it covers the first lines).
- Each step title ends with a small link to itself, named "Link to step 3".

## 5. The Lean files section

One `<details class="file">` per file in today's order: the locked statement, definitions, main proof, lemmas. An
entry reproduces its file in order. Lines that belong to no declaration (imports, header comment, `namespace`,
`open`) are coloured code. A declaration that lives here is its full block. One that lives in a step is a single line:
trigger, then "shown in full in step 2".

Each entry starts with **"The whole file as plain text"**, a link to `/blob/<sha>.txt`. The site already serves blobs
for the snapshots; add the current files. The sha is `sha1("blob " + byteLength + "\0" + content)`.

## 6. Printing

What is open prints; what is closed does not. Statements therefore print by default and long proofs do not (835 would
otherwise be dozens of pages). Print always uses the light colours. Code wraps. Hide the top bar, on-page nav, Pin,
Close and summary markers. Triggers print as plain text. `#refs` prints with its heading, "References and
definitions", every preview in normal flow, and the addresses of external links written out.

## 7. Accessibility

- A trigger is a real button. Its name is the phrase itself; do not add an `aria-label`.
- A preview has `role="dialog"` and `aria-labelledby` its heading. The heading has `tabindex="-1" autofocus`, so a
  screen reader starts there. It is not modal: the page stays reachable.
- Statement code wraps, so it needs no tab stop. Proof code scrolls sideways: `tabindex="0" role="group"` with the
  label "Lean proof of `<name>`". Replace today's `role="region"`: dozens of landmarks with one name are noise.
- Tap targets: Pin, Close and summaries are at least 44 px high. Triggers in a sentence keep the line height (WCAG
  2.5.8 exempts them).
- Triggers have a dotted underline in the link colour, so they do not rely on colour. Forced colours keep it.
- No opening animation. The scroll nudge follows the page's `scroll-behavior`, already off for reduced motion.
- Every state is reachable by keyboard: Tab to the phrase, Enter, Tab through the preview, Escape.

## 8. Sample HTML

One step (code shortened; `…` marks coloured spans):

```html
<li class="pstep" id="proof-1">
<h3>One colour class is a Steiner system <a class="self" href="#proof-1" aria-label="Link to step 1">#</a></h3>
<p>Suppose <math>…</math> colours <button type="button" class="ref" popovertarget="pv-ref-colorable-iff">suffice</button>. …</p>
<div class="eq"><math class="tml-display" display="block">…</math>
<details class="tex"><summary>LaTeX source</summary><pre class="plain"><code>(k-i) \;\Big|\; …</code></pre></details></div>
<p class="cont">This fails for …</p>
<div class="inlean"><p class="small">In Lean. Compare with the text above.</p>
<details class="decl" open><summary>Lean statement: <code>exists_isLarge</code></summary>
<div class="target" id="decl-exists_isLarge">
<pre class="shiki stmt"><code><span class="line">…</span></code></pre>
<p class="small">Definitions in this statement:
<button type="button" class="ref code" popovertarget="pv-decl-IsLarge">IsLarge</button></p>
<details class="pf"><summary>Lean proof, 42 lines <span class="mark">✓ Checked by the Lean kernel</span></summary>
<div class="target" id="code-exists_isLarge">
<pre class="shiki" tabindex="0" role="group" aria-label="Lean proof of exists_isLarge"><code>…</code></pre>
<p class="small"><a href="#lean-ExactCover">Notes in the file</a></p>
</div></details>
</div></details></div>
</li>
```

(The formula is from step 2, shown here for its markup.) Two previews, in `#refs`:

```html
<section id="refs"><h2>References and definitions</h2>
<div popover class="pv" id="pv-ref-steiner-system" role="dialog" aria-labelledby="pv-ref-steiner-system-h">
<div class="pvbar"><span class="small">Term</span>
<button type="button" class="pin" aria-pressed="false" hidden>Pin</button>
<button type="button" popovertarget="pv-ref-steiner-system" popovertargetaction="hide">Close</button></div>
<h3 id="pv-ref-steiner-system-h" tabindex="-1" autofocus>Steiner system</h3>
<p>…</p></div>
<div popover class="pv" id="pv-decl-IsLarge" role="dialog" aria-labelledby="pv-decl-IsLarge-h">
<div class="pvbar">… as above, with "Lean definition" …</div>
<h3 id="pv-decl-IsLarge-h" tabindex="-1" autofocus><code>IsLarge</code></h3>
<p><code>f</code> colours the <code>k</code>-sets with <code>k+1</code> colours and every colour class is a Steiner system.</p>
<pre class="plain stmt"><code>def IsLarge (n k : ℕ) (f : Finset (Fin n) → Fin (k + 1)) : Prop :=
  ∀ c, IsDesign n k (fun B =&gt; f B = c)</code></pre>
<p><a href="#decl-IsLarge">Full code, in Basic.lean</a></p></div>
</section>
```

## 9. CSS and script

New tokens: `--pop` (preview background: `#fff` light, `#232426` dark) and `--shade` (`0 8px 28px rgb(0 0 0/.22)`).
New classes: `ref`, `code`, `pv`, `pvbar`, `pin`, `pinned`, `pstep`, `self`, `eq`, `tex`, `cont`, `inlean`, `decl`,
`pf`, `file`, `stmt`, `ctx`, `target`. The parts that are easy to get wrong:

```css
[hidden]{display:none!important}
.ref{display:inline-block;max-width:100%;font:inherit;color:inherit;text-align:inherit;background:none;border:0;padding:0;cursor:pointer;
 user-select:text;text-decoration:underline dotted var(--link) 2px;text-underline-offset:.2em}
@supports selector(:popover-open){#refs>h2{display:none}}   /* never hide #refs itself */
/* Never set `display` on .pv: it would show closed previews. */
.pv{inset:auto 0 0 0;margin:0;width:100%;max-width:none;max-height:50dvh;overflow:auto;padding:.8rem 1.1rem;
 color:var(--ink);background:var(--pop);border:1px solid var(--line);box-shadow:var(--shade)}
@media (min-width:48rem){@supports (position-area:bottom){
 .pv:not(.pinned){inset:auto;position-area:bottom span-right;position-try-fallbacks:flip-block,flip-inline,flip-block flip-inline;
  width:min(34rem,92vw);max-height:60vh;margin:.3rem 0}}
 .pv.pinned{inset:auto 1rem 1rem auto;width:clamp(20rem,calc((100vw - 48rem)/2 - 1rem),34rem)}}
.stmt{white-space:pre-wrap}
@media print{.pv{display:block!important;position:static!important;max-height:none;border:0;box-shadow:none}#refs>h2{display:block!important}}
```

Script: about 3 KB in `site/site.js`, one listener per event on `document`. Its jobs: open a link's target (section
4), hide or show the statements, pin, nudge, close on a same-page link. `toggle` events do not bubble, so listen in
the capture phase. Today's file returns early when there is no menu; put the new code outside that function.

## 10. Build list

0. **Try three browser features first**, in a hand-written page, in current Chromium, Firefox and Safari: opening
   closed ancestors from a `#link`; anchor positioning from `popovertarget`; focus returning on Escape. This design
   relies on them and they were **not** tested while writing it (no browser was available). If the first fails, the
   script covers it. If the second fails, that browser gets the bottom sheet.
1. **Parser.** `declarations(src)` returns `{kind, name, start, split, end}` in lines. A declaration starts at column
   0, after optional attributes and modifiers, with `theorem|lemma|def|abbrev|instance|structure|class|inductive|notation`,
   and takes in the docstring and any `open … in` line before it, even across a blank line. It ends before the next
   column-0 line (lines starting with `|` belong to it). For a theorem or lemma, `split` is the first line ending in
   `:=` or `:= by`; none found stops the build. Short names drop the prefix `<word>.variants.`.
   *Test:* 17, 20, 50, 10 and 1 declarations for 1084, 269, 835, 889 and `ExistsPrimeGe`; every theorem splits; no name
   occurs twice in one problem.
2. **Slicing.** Colour each file once, then cut the output at newlines (it has one line per source line).
   *Test:* for each file, the pieces put together equal the source.
3. **Prose.** Find `[phrase](ref:…)` and `[phrase](lean:…)` *before* splitting on `$`, as a phrase may hold maths. Split a
   paragraph at each `$$…$$` into `<p>`, `<div class="eq">`, `<p class="cont">`, as `<details>` may not sit in a `<p>`.
   *Test:* the number of `class="tex"` blocks in `#proof` equals the number of `$$` formulas in the `.md` file; no
   `](ref:` or `](lean:` is left in the HTML; no `<details` lies between `<p>` and `</p>`.
4. **Homes, steps, claim block, files section** (sections 1, 2, 5).
   *Tests:* each parsed declaration has exactly one `id="decl-…"`; those named in `lean:` lines have it inside `#proof`;
   every `details.decl` in `#proof` has `open` and no `details.pf` has; all ids from before the change that start
   with `lean-`, `statement-` or `defs-` still exist; ids are unique; each file entry links to a blob equal to the file.
5. **Dependencies.** Find names of the problem's own declarations as whole words in the statement and in the proof;
   for `A.b` also match `.b`. Leave out names of one letter (`f`, `a`, `v`) in proofs, and in statements where
   the statement binds that letter itself: they are usually variables. This is a text search, so the labels say
   "Definitions in this statement" and "The proof uses", with no claim of completeness.
   *Test:* `refute_sound` lists `IsDesign, decode, Cert, refute`; `tail_bound` uses `sum_inv_sq_le`; `easy_upper_d2`
   lists `f`, and `sector_inner`, which binds `a`, lists nothing.
6. **Previews and triggers**, also in the timeline.
   *Tests:* every `popovertarget` names an element with `popover`; every preview has a trigger outside itself; `#refs` lies in no
   `<details>`; no `class="shiki` inside `#refs`; no `href="#lean-` inside `#process`; an external link has `https:`.
7. **CSS**, including print. *Check by eye* at 400 px and 1280 px, light and dark, and in print preview: 1084 step 1, 269
   steps 5 and 6, 835 step 6; no sideways scrolling of the page itself.
8. **Script.** *Tests:* at most 10,240 bytes; still one `<script>` per page. *By hand:* pin, open another, Escape twice;
   follow `/p/erdos-835/#code-refute_sound` from another page; repeat with JavaScript off.
9. **Trust and weight.** *Tests:* the existing ✓ test passes; no ✓ in a `details.decl` summary, in `#refs` or in a step
   title; 835 is at most 400 KB (451 KB today) and every other page at most 40 KB more than today. Extend the link check in
   `main()` to `/p/<id>/#fragment` links.

## 11. Rejected

- Lean statements closed by default: hides the one thing only a person can check.
- Lean proofs open by default: 81 lines in the middle of an argument that the kernel already covers.
- Previews on hover: no touch equivalent, covers the sentence being read, and steals or loses focus.
- `<a>` triggers with cloned content: wrap and copy better, but need the script for everything.
- `<dialog>`: modal, or needs a script. Footnotes or a side column: no room at 400 px.
- A preview copy beside each trigger: ships the same text many times.
- Fetching code or previews on demand: fails without JavaScript and in print.
- Coloured code in previews: about five times the bytes for a few lines.
- Whole files inside a step: `Checker.lean` is 235 lines, and a step is about one lemma of it.
- Remembering what is open: a shared link would then look different to each reader.

## 12. Optional, beyond the brief (not in the build list)

- A checklist per step ("prose holds", "statement matches"), kept in the browser, exported as text for
  `lean/reviews.json`, which only a person may edit.
- A "Report a problem with this step" link to a prefilled GitHub issue.
- A short "How to read a Lean statement" preview: `∀`, `∃`, `→`, `(h : …)`, `Finset`, `Fin n`.
- Classes instead of the inline Shiki colours: they are about 245 KB of the 451 KB of 835.
