# 1. The journey

Data: `data/journey.json` (8 chapters, one station for every theorem on the board, 4 landmarks). This file says how it feels.

## 1.1 The person

Somebody told them: "this is a fantastic place to learn Lean and how it works". They have never been here. They may never have seen
Lean. They know school mathematics, perhaps more. English may be their second language. They are on a phone as likely as on a desktop.
They owe us nothing and will leave at the first page that makes them feel stupid.

## 1.2 Minute by minute

| Minute | Where | What they see and do |
|---|---|---|
| 0:00 | `/` | Today's home page, with one new block directly under the first picture: **"New to Lean? Start here."** One sentence: "Read one short theorem slowly. It takes about ten minutes." One button, `Start` → `/learn/`. Nothing else on the home page moves. |
| 0:20 | `/learn/` | The gate picture (theme `journey`, item `hero`). Three short paragraphs: what Lean is (a program that checks every step of a proof), what this site is (34 theorems, each checked, each explained), what the path is (34 stations in 8 chapters; stop anywhere; your place is kept in this browser only). Then the map of the chapters as a list, and one button: **"Station 1: a prime at least n"**. Below it the five side doors of 1.6. |
| 1:00 | `/learn/how-lean-checks/` (optional, 3 minutes; linked from `/learn/` and from station 1) | The kernel loop (item `kernel-loop`), not started until pressed. Three cards: *a statement* says what is claimed; *a proof* is a list of steps; *the kernel* is a small strict program that accepts or refuses each step. Then the sentence that this whole site is built on: **"Lean checks the proof. It does not check that the statement says what we meant. Only a person can."** |
| 2:00 | `/p/example-exists-prime-ge/` | The station bar says "Station 1 of 34 · First steps" (the build counts; no number of theorems is written by hand anywhere). The block "New at this station" lists three Lean ideas. The claim: mathematics on one side, Lean on the other, marks **a** and **b**. They press `n = 7`, `n = 10`, `n = 20` on the stepped picture. |
| 5:00 | same, `#proof-1` | Step 1: the proof is one line, a name from Mathlib. They tap `Nat.exists_infinite_primes` and a popup shows what it says. |
| 7:00 | same, `#proof-2` | Step 2: Euclid's idea, in four small moves, each one line of real Lean beside its sentence and its numbers (n = 5 gives 121 gives 11). |
| 11:00 | end of the page | "What you can do now": the sentence `can` of the station. Two buttons: **"Next: Fermat's right triangles"** and "Stop here. Your place is kept." A third, quiet line: "Did the Lean say what the words said? You can check it as a reader." → Human Needed. |
| later | any page | The menu shows "Guided path: station 2 of 34" under Home, with a link "Continue". |

The first station must work for a person who reads only the pictures and the sentences marked "With numbers". Everything else is depth.

## 1.3 What every station does

1. **Says where you are**: "Station 14 of 34 · The primes", with the way back to `/learn/` and to the stations before and after.
2. **Names what is new**: at most three Lean ideas (`meets` in `journey.json`). Each is a popup that is marked "new at this station" here, and
   "met at station 3" on every later page, with a link back.
3. **Never assumes an earlier station.** A reader who arrives from a search engine at station 20 gets the same popups. The path is an order,
   not a lock: nothing is hidden until an earlier station is done.
4. **Ends with what you can do now** (`can`), in one sentence that starts with a verb.
5. **Counts honestly.** A station is "visited" when the reader has opened its last step or pressed "Next". There is no score, no streak, no
   badge, no praise. Reason: a reader who is rewarded for pressing will press (the same reason that Human Needed gives no praise for "yes").

## 1.4 The order, and why

Chapters go from statements that need school mathematics to those that need a special field (`level` in `lean/review-guide.json`).
Inside a chapter the order follows the menu order of `lean/themes.json` where that is also the order of difficulty.

| Chapter | Stations | The Lean that is learned | Landmark at its end |
|---|---|---|---|
| 1 First steps | 1 | What a statement is: name, inputs, claim. `∀` as an input, `∃`, `∧`, `sorry`, a proof term, `let`, `have`, `⟨ ⟩` | |
| 2 Fermat's whole numbers | 2 | `{ }` and `( )`, named conditions, `→`, the order of `∃` and `∀`, a type that depends on a number | Fermat's Last Theorem |
| 3 Counting and colouring | 6 | Definitions, `Finset`, function application, notation, type classes `[ ]`, sets, infinite sums, Lean's "junk values", a proof by computation, an integral | |
| 4 The primes | 4 | `∃ C, ∀ x`, finite sums, floor and coercion, one proof using another, limits with `Tendsto`, complex numbers | |
| 5 The zeta function | 3 | Set-builder, `.Finite`, `.ncard`, comparing two statements | The Riemann hypothesis |
| 6 Tools of analysis | 5 | Derivatives, intervals, one-sided limits, `ContDiff`, local notation, abbreviations | |
| 7 Flows | 12 | Project definitions, `fun`, structures, uniqueness, integrals over sets, long statements in pieces, reading a theorem turned around, edge cases | Navier–Stokes |
| 8 Machines | 1 | A four-word statement on top of long definitions | P versus NP |

The operator named the landmarks in the order Navier–Stokes, Fermat, Riemann, P versus NP. This design reaches them in the order
Fermat, Riemann, Navier–Stokes, P versus NP, because the two Fermat statements are the only ones besides the first that need school
mathematics alone, and a beginner needs them second. This is decision D1 for the operator (`design.md`, section 5).

## 1.5 The four landmarks: honest pages

A landmark is not a station. It is a page that the path reaches, looks at, and leaves. Its picture is from the theme `millennium`: the two
friends at the lookout, the landmark far away. **In no picture are they at the landmark.**

Rules for the text of a landmark, which the build checks:

- It has three headings in this order: **"What we proved on the way here"**, **"What that does not show"**, **"Where the problem stands"**.
- Under the first: the stations of the chapter, each with its one-line card from `lean/themes.json`.
- Under the second: for Navier–Stokes and P versus NP the sentences of `ours` in `lean/programme.json`, unchanged; for Riemann the sentence
  "None of this is the Riemann hypothesis. We do not attempt an independent proof."
- Under the third: `claimed` and `accepted` of `lean/programme.json`, unchanged, with `asOf`. **No sentence about the state of a Millennium
  problem is written anywhere else in the path.** So when the facts change, one file changes.
- The words "solved", "settled", "proved", "refuted" about a Millennium problem appear on a landmark only inside text taken from
  `lean/programme.json`, or with "not" directly before them. `scripts/claims.test.mjs` is extended to the path's files.
- About flows the path never writes that nobody knows something, or names a famous open question, without naming the claim of November
  2026 in the same text (the rule of `scripts/claims.test.mjs`). "Not settled" is always allowed and is what the path uses.
- For Fermat's Last Theorem: "It is not proved here. It was proved in 1995, and has complete Lean proofs elsewhere since 2026." The two
  stations are Fermat's own right-triangle theorem and a theorem of Schur. The path says what each has to do with it in one sentence.
- Credits follow `plan/prior-art.md`: a landmark or station never says "first", and never "none found" unless section 0 of that plan was done.

## 1.6 Side doors

On `/learn/`, under the start button, as plain links with one line each (`doors` in `journey.json`):

| Door | For | Leads to |
|---|---|---|
| Show me one whole proof now | The impatient | `/p/example-exists-prime-ge/#proof-2` |
| I know the mathematics | A mathematician | The list of theorems, with the advice to turn on two columns |
| I know Lean | A Lean user | `/graph/`, the Lean files, "Check it yourself" |
| I want to check a statement | A proof reader | `/human-needed/` |
| Take me to the famous problems | The curious | `/millennium/`, with "We have proved none of them" in the link text |

## 1.7 Leaving and coming back

- **What is kept:** in `localStorage`, one key `pf`, a JSON object: `{ v: 1, at: "<station id>", seen: ["<id>", …], cols: "one"|"two", steps: "all"|"steps", fold: {…} }`.
  At most 2 KB. Nothing else. No cookie, no server, no account, no identifier.
- **What the reader is told:** on `/learn/`, one line: "Your place is kept in this browser only. We never see it." and a button "Forget my place"
  that removes the key and says so.
- **Coming back:** `/learn/` shows "Continue at station 5" above the map, and the map marks visited stations with a filled dot and the word
  "visited" (not colour alone). The menu item shows the same.
- **Without storage or without a script:** the path is plain pages with "Next" and "Back" links. Nothing is remembered and nothing breaks.
- **Another device:** nothing follows the reader. `/learn/` says how to carry on by hand: every station has an address.

## 1.8 Other readers

| Reader | Arrives at | Needs | The format gives |
|---|---|---|---|
| **A mathematician**, new to Lean | A theorem page, from a link | The statement first, the proof idea, how far to trust it | Two columns by default on a wide screen; the claim before everything; "Read it piece by piece" open; proofs of Lean closed; `LaTeX source` under every formula |
| **A Lean user** | A theorem page or `/graph/` | The real code, names, what rests on what, how to rebuild | "Open all"; copy buttons; names as written in the files; "This step uses / is used by" from `lean/graph.json`; the Lean files section as today |
| **A proof reader** | `/human-needed/` | One question at a time | Unchanged. The theorem page links there from the claim, and shows the same cards without the questions |
| **A person on a phone** | Anywhere | No sideways scrolling, big targets, little data | One column; steps one at a time by choice; pictures load when they come near; loops load only when pressed; popups as a sheet from below |
| **A person with a screen reader** | Anywhere | Structure, names, no traps | Headings for every step; step links with `aria-current`; marks announced with their letter, beginning and end; every picture with a text that says what it shows; a text for every animation that says what happens; nothing moves by itself |
| **A person who prints** | A theorem page | The argument on paper | All steps in order, the open blocks, every frame of a stepped picture, the key frames of a loop, the popups as a list at the end |

Minute by minute for the mathematician: 0:00 the claim in two columns; 0:30 they compare marks a, b, c; 1:00 "Easy to miss" tells them
that ℕ starts at 0; 2:00 they open the definitions that the statement rests on, each in a popup that can be pinned; 4:00 they read the
steps as headings and sentences only; 6:00 they open the one Lean lemma that they doubt. If something is wrong, the report link is at
the foot of that very step.

## 1.9 A new theorem joins the path

The board grows. On 2026-12-27 it has 34 theorems, three more are about to join and a fourth is being proved. **The number of
stations is never written by hand**: every "of 34" on a page, in `/learn/` and in a test is counted by the build from `lean/problems.json`.

A new theorem is complete for readers only when it has all of this, and `scripts/proof-format.test.mjs` fails and names what is missing:

| It needs | Where | The test fails when |
|---|---|---|
| A station | `lean/journey.json`: a chapter, a place in its order, `minutes`, `meets` (0 to 3), `can` | An id of `lean/problems.json` is in no chapter, or in two; or a station names no problem and is not marked `coming` |
| A theme | `lean/art/inventory.json`: all fields of section 7.2, with a `signature` | A problem has no theme; or its signature breaks the rule of distance (7.4) |
| Art rows | the same theme: one `hero`, one `motion` at the claim, and a `scene` or a reason `noScene` | A row is absent. A row with the status `missing` is allowed and is counted on `/progress/` |
| Step data | `lean/explain/<id>.md` and `lean/proof/<id>.json` at level 0 or more | Either file is absent |
| The older needs | `lean/themes.json` (group, order, motif, accents, card), as `CLAUDE.md` says | As today |

- **Before it is on the board** a theme and a station may be written with `"coming": true`. The tests then do not ask for its page, and
  the path does not show it. When the id appears in `lean/problems.json`, the test fails until `coming` is removed. Four are written so
  in this change: `ns-space-helicity`, `ns-plane-friction-to-zero`, `ns-space-friction-to-zero`, and a placeholder for the theorem
  about flows that look the same at every height, whose id and statement are not fixed.
- **Its place** follows the rule of 1.4: the chapter of its mathematics, and inside it after the stations whose Lean ideas it uses.
  A new station never changes the address of a page. It changes "station n of m" on later stations, which is counted, and the stored
  place of a reader is an id, not a number, so nobody loses their place.
- **Its theme is written from the locked statement**, not from the title. "Must be true" is read against the Lean before any picture is made.
