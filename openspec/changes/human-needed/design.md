# Design: Human Needed

The reader has never heard of this project, of Lean, or of proof checkers. They saw two words in a menu. Every
choice below follows from that. Counts such as 25 and 0 are computed at build time, never typed.

Contents: 1 stories, 2 page map, 3 wireframes, 4 data, 5 final copy, 6 two items in full, 7 old links,
8 what moves and what is cut, 9 what else is pending, 10 accessibility, no JavaScript, measuring, 11 decisions.

## 1. Stories

| Who | What they know | What they want | When they would leave | What we do |
|---|---|---|---|---|
| **S1. Curious, no mathematics** | School maths, long ago | To learn what "Human Needed" means, and if it is for them | At the first unexplained word, or when they feel tested | Plain landing; one item that needs only primes; a kind, honest "none of these?" |
| **S2. Mathematician, no Lean** | Their field | To judge one theorem and go | When asked to learn Lean, or to scroll past 24 others | Groups by knowledge; each piece of Lean explained beside it |
| **S3. Lean user** | Lean and Mathlib | The exact text, the definitions, the file | When the code is chopped up or hidden | Step 2 is one click from step 1, and holds the exact text with links to the files |
| **S4. Sent a link to one theorem** | That a friend asked | To see what is asked, without the rest of the site | When the page assumes they have seen the landing page | Step 1 explains itself in four sentences |
| **S5. Back a second time** | The routine | Another one, and what became of the first | When they cannot tell what they did, or whether it counted | Opened links look different; "Done" list; answers visible on GitHub |
| **S6. On a phone, in between** | Any of these | One small thing with one thumb | At code that scrolls sideways, or a jump that loses their place | One column, code that wraps, full-width button, short pages |

A story ends well if the reader sends an answer, or knows within a minute that this is not for them.

## 2. Page map

```
 any page: menu "Human Needed"          a badge, or a link from a friend
        |                                        |
        v                                        v
 /human-needed/  --"Try an easy one"-->  /human-needed/<id>/          1 The claim
   ^    ^  \---- a title in the list -->         | "Next: compare it with Lean"
   |    |                                        v
   |    |                                /human-needed/<id>/compare/   2 Compare
   |    |                                        | "Next: 4 questions"
   |    |                                        v
   |    |                                /human-needed/<id>/answer/    3 Answer
   |    |                                        | "Answer on GitHub" (new tab)
   |    |                                        | then the link "I have sent it"
   |    |                                        v
   |    +---"Choose another one"---------/human-needed/thanks/
   +--------"All statements", at the top of every page
```

One primary button (class `btn go`) per page:

| Page | Primary button | Other ways on |
|---|---|---|
| Landing | Try an easy one | The list |
| 1 The claim | Next: compare it with Lean | All statements; the steps |
| 2 Compare | Next: {n} questions | Back; all statements; the steps |
| 3 Answer | Answer on GitHub (new tab) | Back; "I have sent it"; no account |
| Thanks | Choose another one | All answers on GitHub |

Rules:

- **Where am I:** each item page starts with the link "All statements", then the three steps with the current one
  marked, then the name of the theorem. The browser's Back button always does what the reader expects, since every
  step is a page.
- **No jumps:** no link in `<main>` on these pages starts with `#`, and none leads to a place inside another
  Human Needed page.
- **The easy one** is the first statement that still waits, by level (school, degree, field) and then in the order
  of `lean/review-guide.json`. If it is not of level school, the button says "Start with one".
- 25 × 3 + 2 = 77 pages today. Each is about 20 KB of menu plus its own text.

## 3. Wireframes

`[[ ]]` is the primary button, `[+]` a closed `<details>`, `[-]` an open one.

### Landing

```
PHONE                                   DESKTOP (46rem column beside the menu)
+--------------------------------+      +----------+---------------------------------------------+
| = Menu   Lean progress board   |      | Home     | Human Needed                                |
+--------------------------------+      | >Human   | This site has proofs of 25 theorems: ...    |
| Human Needed                   |      |  Needed  | But Lean reads only its own language ...    |
| This site has proofs of 25 ... |      |  25 wait |                                             |
| But Lean reads only its own .. |      | Findings | 0 of 25 have been read by a person.         |
| +----------------------------+ |      | Map      |                                             |
| | 0 of 25 have been read ... | |      | ...      | What you would do                           |
| +----------------------------+ |      |          | 1. Read ...  2. Read ...  3. Answer ...     |
| What you would do              |      |          | You do not check the proof ...              |
| 1. Read one theorem in words.  |      |          | [[ Try an easy one ]]                       |
| 2. Read its translation. ...   |      |          | You only need to know what a prime is.      |
| 3. Answer three or four ...    |      |          |                                             |
| You do not check the proof ... |      |          | What is waiting                             |
| [[     Try an easy one      ]] |      |          | [-] School maths                  2 waiting |
| You only need to know ...      |      |          |     Example: a prime at or above every n    |
|--------------------------------|      |          |     You should know what a prime is. Abou.. |
| What is waiting                |      |          |     Fermat's right-triangle theorem ...     |
| [-] School maths     2 waiting |      |          | [+] Some university maths        12 waiting |
|     Example: a prime at ...    |      |          | [+] A special field              11 waiting |
|     You should know what a ... |      |          | None of these for you?  ...                 |
|     Fermat's right-triangle .. |      |          |                                             |
| [+] Some university  12 waiting|      |          | Done                                        |
| [+] A special field  11 waiting|      |          | Nothing yet. ...                            |
| None of these for you? ...     |      |          | [+] Before you trust us                     |
| Done                           |      +----------+---------------------------------------------+
| Nothing yet. ...               |
| [+] Before you trust us        |
+--------------------------------+
```

### 1 The claim

```
PHONE                                   DESKTOP
+--------------------------------+      +--------------------------------------------------------+
| < All statements               |      | < All statements                                       |
| (1 The claim) 2 Compare 3 Ans. |      | (1 The claim)    2 Compare    3 Answer                 |
| Example: a prime at or ...     |      | Example: a prime at or above every n                   |
| | New here? A computer ...   | |      | | New here? A computer program called Lean ...       | |
| You should know ... About 5 .. |      | You should know what a prime is. About 5 minutes ...   |
| In everyday words              |      | In everyday words                       +-----------+  |
| ...            [drawing]       |      | However large a number you pick, ...    | drawing   |  |
| The exact claim                |      | The exact claim                         +-----------+  |
| ...                            |      | For every natural number n there is a prime p >= n.    |
| [+] The same as a formula      |      | [+] The same as a formula                              |
| Weak points we know of         |      | Weak points we know of                                 |
| - ...                          |      | - It is already in Mathlib. ...                        |
| [[ Next: compare it w. Lean ]] |      | [[ Next: compare it with Lean ]]                       |
+--------------------------------+      +--------------------------------------------------------+
```

### 2 Compare

```
PHONE                                   DESKTOP
+--------------------------------+      +--------------------------------------------------------+
| < All statements               |      | < All statements                                       |
| 1 The claim (2 Compare) 3 Ans. |      | 1 The claim    (2 Compare)    3 Answer                 |
| Example: a prime at or ...     |      | Example: a prime at or above every n                   |
| Does the Lean say the same?    |      | Does the Lean say the same?                            |
| | THE EXACT CLAIM            | |      | | The exact claim: For every natural number n ...    | |
| Piece by piece                 |      | Piece by piece                                         |
| `theorem exists_prime_ge ...`  |      | `theorem exists_prime_ge ...`  Let n be a natural ...  |
|   Let n be a natural number.   |      | -----------------------------------------------------  |
| ------------------------------ |      | `∃ p, n ≤ p ∧ p.Prime`         Then there is a p ...   |
| `∃ p, n ≤ p ∧ p.Prime`         |      | [+] What do the signs mean?                            |
|   Then there is a p ...        |      | Names defined for this statement   (only if any)       |
| [+] What do the signs mean?    |      | Easy to miss                       (only if any)       |
| Names defined ... Easy to ...  |      | [+] The exact text, for people who read Lean           |
| [+] The exact text ...         |      | Back: the claim          [[ Next: 3 questions ]]       |
| [[     Next: 3 questions    ]] |      +--------------------------------------------------------+
| Back: the claim                |
+--------------------------------+
```

### 3 Answer

```
PHONE                                   DESKTOP
+--------------------------------+      +--------------------------------------------------------+
| < All statements               |      | < All statements                                       |
| 1 The claim 2 Compare (3 Ans.) |      | 1 The claim    2 Compare    (3 Answer)                 |
| Example: a prime at or ...     |      | Example: a prime at or above every n                   |
| What do you think?             |      | What do you think?                                     |
| Yes, no or not sure. ...       |      | Yes, no or not sure. A "no" is the most useful ...     |
| 1. ...  2. ...  3. ...         |      | 1. Do the words ...   2. ...   3. ...                  |
| [+] See the claim and the ...  |      | [+] See the claim and the Lean again                   |
| Send your answers              |      | Send your answers                                      |
| What you send is public ...    |      | What you send is public, with your GitHub name. ...    |
| [[     Answer on GitHub     ]] |      | [[ Answer on GitHub (new tab) ]]   I have sent it      |
| I have sent it                 |      | [+] No GitHub account?                                 |
| [+] No GitHub account?         |      | Your answer counts for this exact text only: ...       |
| Your answer counts for ...     |      | Back: compare                                          |
| Back: compare                  |      +--------------------------------------------------------+
+--------------------------------+
```

### Thanks

```
PHONE and DESKTOP (one column)
+--------------------------------------------------+
| < All statements                                 |
| [picture "review"]                               |
| Thank you                                        |
| If you have pressed GitHub's button, ...         |
| What happens now                                 |
| 1. ...  2. ...  3. ...                           |
| [[ Choose another one ]]   See all answers       |
+--------------------------------------------------+
```

## 4. Data

All in `lean/review-guide.json`. AI made these judgements; its `about` text must say so.

### Level

Top level `levels`, in this order:

```json
"levels": [
  { "id": "school", "title": "School maths", "text": "Whole numbers, primes, powers." },
  { "id": "degree", "title": "Some university maths", "text": "Limits, series, derivatives, graphs: things from a mathematics degree." },
  { "id": "field", "title": "A special field", "text": "The zeta function, the equations of fluids, and more." }
]
```

Each theorem gets `"level"`. **Rule:** the lowest level at which a reader has met every idea in `words` and in the
questions. Questions about names and history do not count, since "not sure" answers them. `school`: taught in
schools in most countries. `degree`: a usual undergraduate degree in mathematics. `field`: everything else. In
doubt, the higher one. The page calls the sorting a guess.

### Reading time

Computed at build time, never stored. Top level: `"reading": { "wordsPerMinute": 100, "secondsPerLeanLine": 30, "roundTo": 5 }`.

- `W` = words, split at white space in the source text, of `plain`, `words`, `bridge`, all readings in `lines`, the
  readings of the definitions used, `traps`, `weak` and `questions`.
- `L` = lines of the Lean claim plus lines of the bodies of the definitions used (the count that `/review/` shows today).
- minutes = `W / 100 + L / 2`, rounded **up** to a multiple of 5.

The two speeds are assumptions, on the slow side. Nobody has been timed, and the time to think is not in it. So the
page says "about", "of reading" and "estimated from the length", never "takes".

| Statement | Level | W | L | About, minutes |
|---|---|---|---|---|
| `example-exists-prime-ge` | school | 104 | 1 | 5 |
| `fermat-right-triangle` (W without its new bridge) | school | 150 | 2 | 5 |
| `erdos-889-v0-gt-1` | degree | 377 | 7 | 10 |
| `mertens-third` | degree | 251 | 2 | 5 |
| `erdos-269-infinite` | degree | 378 | 8 | 10 |
| `mertens-second` | degree | 229 | 2 | 5 |
| `erdos-835` | degree | 343 | 7 | 10 |
| `mertens-first` | degree | 183 | 2 | 5 |
| `erdos-1084-easy-upper-d2` | degree | 316 | 8 | 10 |
| `liouville-space` | degree | 226 | 2 | 5 |
| `loomis-whitney` | degree | 274 | 4 | 5 |
| `smooth-extension` | degree | 274 | 3 | 5 |
| `ns-square-blowup` | degree | 268 | 6 | 10 |
| `schur-fermat-mod-p` | degree | 235 | 3 | 5 |
| `zeta-classical-zero-free` | field | 304 | 2 | 5 |
| `zeta-zeros-near-height` | field | 288 | 3 | 5 |
| `polya-vinogradov` | field | 279 | 2 | 5 |
| `zeta-zero-free-region` | field | 205 | 2 | 5 |
| `ns-sobolev-six` | field | 273 | 3 | 5 |
| `ns-ladyzhenskaya` | field | 262 | 3 | 5 |
| `ns-energy-cancellation` | field | 262 | 6 | 10 |
| `ns-scaling` | field | 410 | 13 | 15 |
| `ns-periodic-uniqueness` | field | 421 | 36 | 25 |
| `ns-enstrophy-plane` | field | 313 | 7 | 10 |
| `ns-clay-definitions` | field | 702 | 83 | 50 |

W and L were counted from today's files. Small changes from the edits below are fine: the build computes them.

### Bridge

Optional `"bridge"`, one short paragraph, only where the everyday words and the exact claim speak of different
things. Today only `fermat-right-triangle` needs one (a triangle in one, an equation in the other):

> Suppose a right triangle has whole sides $a$, $b$ and longest side $c$, and its area is a square, $s^2$. Then
> $c^4 - (2s)^4 = (a^2 - b^2)^2$, and $a \ne b$. So such a triangle would solve the equation. The equation has no
> solution, so there is no such triangle.

### Edits to existing texts, because "this page" becomes several

| Where | Now | New |
|---|---|---|
| `example-exists-prime-ge`, question 3 | Was this page clear enough to show you how a review works? | Were these pages clear? If not, where did we lose you? |
| `schur-fermat-mod-p`, question 3 | Is the claim that this blocks every proof by congruences fair as we state it on the page? | In everyday words we say that this theorem “shuts that door” for every proof by remainders. Is that fair? |
| `erdos-889-v0-gt-1`, `know` | prime factors, nothing more | prime factors, and what a supremum is |
| `loomis-whitney` (weak), `ns-scaling` (weak) | Our words on the theorem’s page … | Our everyday words … |
| `junk`, second paragraph, last sentence | Under each theorem we list the cases that matter there. | Where such a case matters, you find it under “Easy to miss”. |

Question 3 of the example invites more than yes or no, which is the point: it is how a non-mathematician helps.

## 5. Final copy

`{…}` is filled in by the build. Numbers from one to twelve are words where a sentence starts with them or where
shown as words. Curly quotes and apostrophes on the page. `n` = read, `of` = all with a checked proof, `w` = `of` − `n`.

### Menu item

- Text: **Human Needed**. Below it, in `.gn`: `{w} waiting for a reader`; when `w` = 0: `all {of} read`.
- Place: right after Home, before Findings. Style `.ask`, as today.
- `aria-current="page"` on the landing page, `aria-current="true"` on all pages below it, with the same look.

### Landing page

Title: `Human Needed · Lean progress board`
Description: `{of} computer-checked proofs need a person to check that their statements say what we mean. You need no Lean, and {two} need only school maths.`

> # Human Needed
>
> This site has proofs of {25} theorems: facts of mathematics that were already known. AI wrote the proofs. A
> computer program called Lean checked every step of them.
>
> But Lean reads only its own language, so each theorem had to be translated into it. AI did most of that too. Lean
> cannot tell us whether a translation still says what we mean. For that, we need a person.
>
> **{0} of {25}** have been read by a person.
>
> ## What you would do
>
> 1. Read one theorem in words.
> 2. Read its translation. We explain every part.
> 3. Answer {three or four} questions: yes, no or not sure.
>
> You do not check the proof, and you do not need to know Lean. Most are about {5} minutes of reading, estimated from
> their length. To send your answers you need a free account on GitHub, the public website where this project is kept.
>
> **[ Try an easy one ]**
>
> You only need to know {what a prime is}.

The part above "What you would do" is 78 words. "{three or four}" comes from the smallest and largest number of
questions. "Most are about 5 minutes" is used only if more than half have the same estimate; otherwise: "They are
about {5} to {50} minutes of reading, estimated from their length."

> ## What is waiting
>
> Choose by what you know. The sorting is our guess, so feel free to look around.
>
> **School maths** · {2} waiting
> Whole numbers, primes, powers.
>
> - [{title}](/human-needed/{id}/)
>   You should know {know}. About {5} minutes of reading.
>
> **Some university maths** · {12} waiting
> Limits, series, derivatives, graphs: things from a mathematics degree.
>
> **A special field** · {11} waiting
> The zeta function, the equations of fluids, and more.
>
> **None of these for you?** That is fine, and thank you for looking. If you know somebody who studies or teaches
> mathematics, you could send them this page. Or try the easy one and tell us where our words lost you. That helps too.
>
> ## Done
>
> Nothing yet. A theorem moves here when a person has read it and we have recorded that.

With reviews, the list replaces the sentence "Nothing yet. …": `[{title}](/human-needed/{id}/)`, `Read by a person on {day}.`
Below it, always: `People’s answers are public. [See them on GitHub]({answers}).`

> **[+] Before you trust us**
>
> - **Nothing here is new mathematics.** All {25} theorems were known. For nearly all of them, other people have a
>   Lean proof of the same or a stronger result. [What we found, and where we could not look]({REPO}/blob/main/plan/prior-art.md).
> - **AI wrote the proofs, most of the translations and the explanations on these pages.** The other translations
>   come from a public collection. Any of it can be wrong.
> - **AI may have learnt these proofs from books.** They do not show that AI can find something new.
> - **Everything was checked on one computer.** Nobody else has told us that they repeated it.
> - **Lean’s check rests on a few things that it trusts:** its three standard axioms, the small core program that
>   checks each step, and the definitions in Mathlib, its public library of mathematics.
> - **We do not follow you around.** These pages have no form and no tracking. We learn only what you send.

Other states. **Some read** (0 < `n` < `of`): nothing changes but the numbers and lists. A level with nothing waiting
is left out. **All read** (`w` = 0): the last sentence of paragraph 2 becomes "For that we asked people, and somebody has
now read each one. A second look still helps."; the button is "Take a second look" and leads to the first item by
level; "What is waiting" says "Nothing is waiting. Thank you." and has no groups.

### All item pages, top

- Link: `All statements` with a left arrow (arrow `aria-hidden`), to `/human-needed/`.
- Steps, `<nav aria-label="Steps">` with an `<ol>`: `The claim`, `Compare`, `Answer`. All three are links; the
  current one has `aria-current="step"`.
- Footer: `You do not need the proof for this. If you are curious: [the proof, explained](/p/{id}/).`
- If a person has read it, below the heading: `A person read this statement on {day}. A second look still helps.`

### Step 1, The claim

Title: `{title} · Human Needed`. Description: `Step 1 of 3. Read the claim in words. A person is needed to check that its Lean version says the same.`

> # {title}
>
> **New here?** A computer program called Lean has checked a proof of this theorem. For that, the theorem was
> translated into Lean’s own language. {Nobody has checked yet that the translation says what we mean.} You can, in
> three short steps. You need no Lean. [What is this about?](/human-needed/)
>
> You should know {know}. About {5} minutes of reading in all, estimated from the length. Not for you?
> [Choose another](/human-needed/).
>
> ## In everyday words
> {plain}
>
> This gives you the idea. What counts is the exact claim.
>
> ## The exact claim
> {words}
>
> [+] The same as a formula → {tex}
>
> ## How the two fit together   *(only with a bridge)*
> {bridge}
>
> ## Weak points we know of
> {weak}
>
> This theorem was known before. AI wrote the words on this page, so they can be wrong too.
>
> **[ Next: compare it with Lean ]**

If it has been read, the sentence in braces is: "Somebody has checked that the translation says what we mean, and a
second look still helps." The note about the day is then left out on this page.

The motif drawing stands beside "In everyday words", with its caption as text alternative.

### Step 2, Compare

Title: `Compare: {title} · Human Needed`. Description: `Step 2 of 3. The Lean statement, piece by piece, beside the claim in words.`

> {title} *(small line above the heading)*
>
> # Does the Lean say the same?
>
> **The exact claim.** {words}
>
> ## Piece by piece
> This is the whole Lean statement, cut into pieces. After each piece comes what we think it says. AI wrote these
> explanations, so trust your own reading more.
>
> {lines}
>
> [+] What do the signs mean? → {glossary}, then the heading “Lean never says ‘undefined’” and {junk}
>
> ## Names defined for this statement   *(only if there are any)*
> The statement uses {one name / n names} that Lean does not know by itself. The definitions are part of what you check.
>
> {for each: the reading, then the Lean code}
>
> ## Easy to miss   *(only with traps)*
> {traps}
>
> [+] The exact text, for people who read Lean → the `variable` line if there is one, the whole statement with its
> comment, and:
> The `sorry` at the end is there on purpose: this file fixes only the claim. The proof is in another file.
> Files: {links to the statement and definition files at the commit}. Everything else comes from Mathlib, Lean’s public
> library of mathematics.
>
> **[ Next: {n} questions ]**   Back: the claim

### Step 3, Answer

Title: `Answer: {title} · Human Needed`. Description: `Step 3 of 3. {n} questions: yes, no or not sure.`

> {title} *(small line above the heading)*
>
> # What do you think?
>
> Answer yes, no or not sure. **A “no” is the most useful answer:** it shows us a mistake. You may leave questions out.
>
> {questions, numbered}
>
> [+] See the claim and the Lean again → {words}, the exact Lean statement, and the link “All the explanations” to step 2
>
> ## Send your answers
> The button opens GitHub in a new tab, with the questions filled in. Write your answers there. **What you send is
> public, with your GitHub name.** Nothing is sent until you press GitHub’s own button.
>
> **[ Answer on GitHub (new tab) ]**   [I have sent it](/human-needed/thanks/)
>
> [+] No GitHub account?
> Copy this text, write your answers in, and send it to the person who gave you the link to this page. If nobody did,
> GitHub is the only way to reach us for now. We are sorry about that.
> {button: Copy the text; after a click: Copied} {plain text}
>
> Your answer counts for this exact text only: {file}, fingerprint `{first 12 characters}…`{; …}. If the text changes,
> it needs a new reader.
>
> Back: compare

### Thanks

Title: `Thank you · Human Needed`. Description: `What happens with your answers.`

> # Thank you
>
> If you have pressed GitHub’s button, your answers are there. This page cannot see whether you did.
>
> ## What happens now
> 1. A person of this project reads your answers.
> 2. If something is wrong, we correct the words or the translation. A changed translation needs a new proof, and a new reader.
> 3. If all is well, that person records it by hand, and the theorem moves to “Done” with the date.
>
> One yes does not prove that a translation is right. It means that one more person has looked. No program can do that
> for us.
>
> **[ Choose another one ]**   [See all answers on GitHub]({answers})

`{answers}` = `{REPO}/issues?q=is%3Aissue+in%3Atitle+%22Statement+review%22`.

### Elsewhere

| Place | Text |
|---|---|
| Badge, not read (cards, proof pages, findings) | `Human Needed: not read yet`, to `/human-needed/{id}/` |
| Badge, read | `Statement read by a person on {day}` (as today), to `/human-needed/{id}/` |
| Home, third of the "ways in" | `Human Needed` / `{unread}` (as today) |
| Call on home and findings, heading | `Human Needed` |
| … text | `**{unread}** Lean checks each proof. It cannot check that the Lean statement says what the theorem means. For that we need people. {Two} of the statements need only school maths.` (The last sentence only while some of level school wait.) |
| … button | `See what is waiting` |
| Findings, "tell us" and "You can help" | text as today, new address |
| README, after the first paragraph | `**Human Needed:** nobody has yet checked that the Lean statements say what they should. You can help, without knowing Lean: [lean.tlatoani.net/human-needed](https://lean.tlatoani.net/human-needed/).` |
| Issue form, `description` | `You have read a statement on https://lean.tlatoani.net/human-needed/ and want to tell us whether it says what we claim.` |

`{unread}` is `unread()` in `site-findings.mjs`, which a test requires word for word.

## 6. Two items in full

Fixed text as in section 5; `$…$` is rendered as mathematics.

### A. `example-exists-prime-ge`, the target of the button

**Step 1.** *All statements · **1 The claim** · 2 Compare · 3 Answer*

> # Example: a prime at or above every n
>
> **New here?** A computer program called Lean has checked a proof of this theorem. For that, the theorem was
> translated into Lean’s own language. Nobody has checked yet that the translation says what we mean. You can, in three
> short steps. You need no Lean. What is this about?
>
> You should know what a prime is. About 5 minutes of reading in all, estimated from the length. Not for you? Choose another.
>
> ## In everyday words
> However large a number you pick, there is a prime at least that large.
>
> This gives you the idea. What counts is the exact claim.
>
> ## The exact claim
> For every natural number $n$ there is a prime $p \ge n$.
>
> [+] The same as a formula: $\forall n \in \mathbb{N}\ \exists\, p \ge n:\ p \text{ is prime}$
>
> ## Weak points we know of
> - It is already in Mathlib. We use it to test our tools.
>
> This theorem was known before. AI wrote the words on this page, so they can be wrong too.
>
> **[ Next: compare it with Lean ]**

"Mathlib" and "natural number" are unexplained for S1. So two edits to this item's data: `weak` becomes "Lean’s public
library, Mathlib, already has it. We use it to test our tools." and `words` becomes "For every natural number $n$ (0,
1, 2, 3 and so on) there is a prime $p \ge n$, that is, a prime that is $n$ or larger."

**Step 2.** *1 The claim · **2 Compare** · 3 Answer*

> Example: a prime at or above every n
>
> # Does the Lean say the same?
>
> **The exact claim.** For every natural number $n$ (0, 1, 2, 3 and so on) there is a prime $p \ge n$, that is, a prime
> that is $n$ or larger.
>
> ## Piece by piece
> This is the whole Lean statement, cut into pieces. After each piece comes what we think it says. AI wrote these
> explanations, so trust your own reading more.
>
> | | |
> |---|---|
> | `theorem exists_prime_ge (n : ℕ) :` | Let $n$ be a natural number. |
> | `∃ p, n ≤ p ∧ p.Prime` | Then there is a $p$ with $n \le p$, and $p$ is prime. Lean works out by itself that $p$ is a natural number. |
>
> [+] What do the signs mean?
>
> [+] The exact text, for people who read Lean
> ```lean
> /-- Euclid: above every natural number there is a prime. -/
> theorem exists_prime_ge (n : ℕ) : ∃ p, n ≤ p ∧ p.Prime := by
>   sorry
> ```
> The `sorry` at the end is there on purpose: this file fixes only the claim. The proof is in another file.
> Files: ExistsPrimeGe.lean. Everything else comes from Mathlib, Lean’s public library of mathematics.
>
> **[ Next: 3 questions ]**   Back: the claim

There are no definitions and no traps, so those two headings are not there.

**Step 3.** *1 The claim · 2 Compare · **3 Answer***

> Example: a prime at or above every n
>
> # What do you think?
>
> Answer yes, no or not sure. **A “no” is the most useful answer:** it shows us a mistake. You may leave questions out.
>
> 1. Do the words and the Lean statement say the same?
> 2. Is the number itself allowed as the prime, and do the words say so?
> 3. Were these pages clear? If not, where did we lose you?
>
> [+] See the claim and the Lean again
>
> ## Send your answers
> The button opens GitHub in a new tab, with the questions filled in. Write your answers there. **What you send is
> public, with your GitHub name.** Nothing is sent until you press GitHub’s own button.
>
> **[ Answer on GitHub (new tab) ]**   I have sent it
>
> [+] No GitHub account?
>
> Your answer counts for this exact text only: ExistsPrimeGe.lean, fingerprint `a3c798256bfe…`. If the text changes, it
> needs a new reader.
>
> Back: compare

### B. `erdos-889-v0-gt-1`, with definitions and a trap

**Step 1.**

> # Erdős 889: two new primes (Erdős–Selfridge 1967)
>
> **New here?** … *(as in A)*
>
> You should know prime factors, and what a supremum is. About 10 minutes of reading in all, estimated from the length.
> Not for you? Choose another.
>
> ## In everyday words
> Start at n and look at n itself and the numbers that follow it. Count the prime factors of each that did not divide
> any earlier number from n on. Apart from eight small values of n, some number brings at least two new primes at once.
>
> This gives you the idea. What counts is the exact claim.
>
> ## The exact claim
> For a natural number $n$ and $k \ge 0$, let $v(n,k)$ be the number of primes that divide $n+k$ and divide none of
> $n, n+1, \dots, n+k-1$. Let $v_0(n) = \sup_k v(n,k)$. Then $v_0(n) > 1$ for every $n$ outside $\{0,1,2,3,4,7,8,16\}$.
>
> [+] The same as a formula: $v_0(n) = \sup_{k \ge 0} \#\{\,p \mid n+k : p \nmid n+i \text{ for } 0 \le i < k\,\} > 1 \quad (n \notin \{0,1,2,3,4,7,8,16\})$
>
> ## Weak points we know of
> - The theorem does not say that the eight numbers are real exceptions, although the comment in the source reads that
>   way. They are: if two new primes divide $n+k$, both are larger than $k$, so $n \ge k^2+2k+2$, and few cases are left.
>   We worked these out with a short program, not in Lean.
> - The real question of Erdős and Selfridge is whether $v_0(n)$ tends to infinity. This says nothing about it.
> - The definitions are copied from Google DeepMind’s formal-conjectures. We did not write them.
>
> This theorem was known before. AI wrote the words on this page, so they can be wrong too.
>
> **[ Next: compare it with Lean ]**

**Step 2.**

> Erdős 889: two new primes (Erdős–Selfridge 1967)
>
> # Does the Lean say the same?
>
> **The exact claim.** *(as in step 1)*
>
> ## Piece by piece
> This is the whole Lean statement, cut into pieces. After each piece comes what we think it says. AI wrote these
> explanations, so trust your own reading more.
>
> | | |
> |---|---|
> | `theorem erdos_889.variants.v0_gt_1 :` | The name, as in the source. |
> | `∀ n : ℕ,` | For every natural number $n$ … |
> | `n ∉ ({0, 1, 2, 3, 4, 7, 8, 16} : Finset ℕ) →` | … that is not one of these eight … |
> | `1 < v₀ n` | … $v_0(n)$ is more than 1. The value may be infinite in Lean; the definition is below. |
>
> [+] What do the signs mean?
>
> ## Names defined for this statement
> The statement uses two names that Lean does not know by itself. The definitions are part of what you check.
>
> `(n + k).primeFactors` is the set of primes that divide $n+k$, each once. `filter` keeps those $p$ that divide no $n+i$
> with $i$ in `range k`, which is $0, 1, \dots, k-1$. `card` counts them. For $k = 0$ nothing is excluded, so $v(n,0)$ is
> the number of primes that divide $n$.
> ```lean
> /-- $v(n,k)$ counts the prime factors of $n+k$ which do not divide $n+i$ for all $0 \le i < k$. -/
> def v (n k : ℕ) : ℕ :=
>   ((n + k).primeFactors.filter (fun p =>
>     ∀ i ∈ range k, ¬ p ∣ n + i)).card
> ```
> The supremum of $v(n,k)$ over all natural $k$. It lives in `ℕ∞`, the natural numbers with infinity added, so an
> unbounded set would give infinity and not 0.
> ```lean
> /-- $v_0(n)$ is the supremum of $v(n,k)$ for all $k \ge 0$. -/
> noncomputable def v₀ (n : ℕ) : ℕ∞ :=
>   ⨆ k, (v n k : ℕ∞)
> ```
>
> ## Easy to miss
> - `¬ p ∣ n + i` means that $p$ does not divide the sum $n + i$. It is not “$p$ divides $n$, plus $i$”.
>
> [+] The exact text, for people who read Lean
> ```lean
> /-- $v_0(n) > 1$ for all $n$ except $n$ = 0, 1, 2, 3, 4, 7, 8, 16 -/
> theorem erdos_889.variants.v0_gt_1 :
>     ∀ n : ℕ, n ∉ ({0, 1, 2, 3, 4, 7, 8, 16} : Finset ℕ) → 1 < v₀ n := by
>   sorry
> ```
> The `sorry` at the end is there on purpose: this file fixes only the claim. The proof is in another file.
> Files: Erdos889V0Gt1.lean, Erdos889.lean. Everything else comes from Mathlib, Lean’s public library of mathematics.
>
> **[ Next: 4 questions ]**   Back: the claim

**Step 3.** As in A, with these questions and this last line:

> 1. Do v(n, k) and v₀(n) in Lean match the definitions in words?
> 2. Is the range of i right: from 0 to k − 1, so that n itself counts as an earlier number?
> 3. Is this the statement that Erdős and Selfridge proved in 1967, as far as you know?
> 4. Do our words make it clear that only one direction is proved?
>
> Your answer counts for this exact text only: Erdos889V0Gt1.lean, fingerprint `64942a132e96…`; Erdos889.lean,
> fingerprint `e66bc6400d0a…`. If the text changes, it needs a new reader.

## 7. Old links

| Old | New |
|---|---|
| `/review`, `/review/`, `/review/index.html` | `site/_redirects`, status 301, to `/human-needed/` |
| `/review/#<id>` | The same redirect. A browser keeps the `#<id>`. Each row of the lists has `id="<id>"`, and `site/human.js` replaces the address by `/human-needed/<id>/`. Without JavaScript the reader lands on the row, one click away; a browser that does not open the closed group shows the landing page |
| `/review/#how`, `#list`, `#read-lean`, `#limits`, `#next`, `#theorems` | The top of the landing page |
| Badges, menu, home, findings, proof pages | The new address in the generator, so no page uses the redirect |
| Issues sent before | Their `/review/#<id>` links work as above. New ones carry `/human-needed/<id>/` |
| Search engines | 301 moves the old address. Titles and descriptions as in section 5. The menu's own search box searches theorem names only and does not change |

`_redirects` (written by hand):

```
/review /human-needed/ 301
/review/ /human-needed/ 301
/review/index.html /human-needed/ 301
```

Try it with `npx wrangler dev` on `build/site`: a plain file server does not read this file.

## 8. What moves, what is cut

| On `/review/` today | Goes to |
|---|---|
| Kicker, lead, count, button | Landing, rewritten |
| "How it works" | Landing, "What you would do" |
| List of 25 with lines of Lean | Landing, in three groups; minutes replace lines |
| "Enough Lean to read a statement", the trap | Step 2 of every item, closed: "What do the signs mean?" |
| Claim, everyday words, formula, weak points, drawing | Step 1 |
| Reading piece by piece, definitions, traps, exact text | Step 2 |
| Questions, GitHub button, plain text, hash | Step 3 |
| "Our limits" | Landing, closed: "Before you trust us"; the point that matters on a page is repeated there in one sentence |
| "What happens with your answer" | Thanks |
| Large picture on top | Thanks. It pushed the text off a phone's first screen |

Cut: the bar "On this page", the open first theorem, "Back to the list" jumps, the `subject` line (`know` tells the
reader more; the field stays in the data), and the sentence that our proofs are poor exposition (nobody reads them here).

## 9. What else is pending, and why it is not on the list

- **The 10 library statements of Fermat's margin** (`lean/LeanBoard/FermatEra/Library/Books.lean`), to be read against
  Euclid and Fermat. A person is needed, but a stranger could not act today: there are no questions, no explanation of
  the Lean, no locked hash that an answer could count for, and no place in `lean/reviews.json`. Left out. They could join
  as a second kind of item once they have an entry in the guide and in `statements.lock`.
- **A test set for the judges that no Claude model wrote** (`lean/FermatEra/judge/results.md`). It needs somebody who
  writes Lean and a brief that does not exist. Left out.
- **Repeating the check on another computer** is possible today and is described on each proof page, but it needs an
  installation and a developer. It is not the question of this page. Left out.
- **The operator's own decisions** in `plan/` and `openspec/` are not for strangers.

## 10. Accessibility, no JavaScript, measuring

**Accessibility.** WCAG 2.2 AA. One `h1` per page and no skipped level. Group counts are text inside `<summary>`, not
colour alone. Buttons and list links are at least 44 px high; on a phone the primary button is as wide as the text.
Pieces and readings are a `<dl>`, in the order piece, reading. Lean pieces wrap; only the exact code scrolls sideways,
in its own box, focusable with `tabindex="0"` and a name. The new-tab link says so. An opened link uses `--soft` with
its underline kept (`.wait a:visited`); nothing depends on noticing it. No animation. Both colour schemes come from
the existing variables. Zoom to 400 % (320 px) without sideways scrolling of the page.

**No JavaScript.** Everything works: groups are `<details>`, steps are pages, the filter by level is the three groups.
`site/human.js` (under 2 KB, only on the landing page and step 3) does two things: it sends old `#<id>` addresses on, and shows the
button "Copy the text", which is `hidden` without it. Text selection by a click (`user-select:all`) stays as the way
without a script. If copying fails, the button says "Please select the text and copy it". `site/site.js` does not change.

**Measured without tracking.** Only what people choose to send, and what we can test ourselves:

- answers received (issues titled "Statement review") and entries in `lean/reviews.json`; answers to question 3 of the example;
- the cold-reader test before release: a reader without context gets only the landing page and says after one minute
  what is wanted, whether it is for them and what they would press; then goes from there to step 3 of one item and says
  on each page where they are and how to go back. Pass: all right, with no word they had to look up on the landing page;
- limits checked by tests: at most 120 words from `h1` to the count; at most 400 visible words on the landing page with
  no reviews; one primary button per page; each page below 80 KB.

We do not count visits and add nothing that would.

## 11. Decisions

| Decision | Instead of | Why |
|---|---|---|
| Each step is a page | One page per item with folds or a script | Back works, no jumps, one button, no script. The price is 77 generated files |
| Definitions are open on step 2 | "On demand" | Only a person can check them (`plan/proofreading-ux.md`: what only a person can check is open). Signs, formula and raw text are on demand |
| Three groups by knowledge | A filter with a script; 25 rows | Same effect, works everywhere, three lines to read |
| Only the first group is open | All closed | Shows what an entry looks like |
| "Translation" on the landing page | "Formalisation", "statement" | Everybody knows what checking a translation is. Later pages add "Lean statement" |
| Minutes by a stated rule | Lines of Lean; no time | Cold readers ask how long. Lines mean nothing to them |
| GitHub account named before the button | On step 3 only | Otherwise people do the work and then cannot send it |
| Answers are written on GitHub | Yes/no buttons here that fill in the link | It would need a script and a form. Worth trying later if answers come back empty |
| One thanks page | One per item with a "next" link | The list already says what is next |
| 301 plus row ids | A stub page at `/review/` | Nothing old remains in the menu's build; works without script |
| `scripts/site-review.mjs` and `site/review.css` keep their names | Renaming | Three modules import it by name; a rename helps no reader |

## 12. Open questions for the operator

1. Is there an address (for example email) for people without GitHub? Today they reach a dead end, and the copy says so.
2. "A person of this project reads your answers": who, and may we say how soon? The copy promises no time.
3. Should the Fermat library get the same treatment next (section 9)?
