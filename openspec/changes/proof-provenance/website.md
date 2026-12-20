# Website: showing a result and the process behind it

Part of the `proof-provenance` change. Sibling files: `journal.md` (what is recorded) and
`centicolons.md` (the grade for progress). This file covers what a visitor to
https://lean.tlatoani.net sees. It is a design, not a spec delta; the deltas come after the
three files agree.

## How to read this

- **Read** means I opened the file in this repository on 2026-12-20.
- **Inference** marks my own reasoning.
- **Unverified** marks a claim I could not test. I ran no browser, phone, screen reader or
  build, and I opened no web page. Every size below is a budget or an estimate, not a measurement.
- Sources in the repository: `lib/src/*.dart`, `scripts/export_problems.dart`,
  `scripts/build-web.sh`, `wrangler.jsonc`, `lean/problems.json`, `lean/journal/erdos-1084/README.md`,
  `lean/LeanBoard/Statements/Erdos1084EasyUpperD2.lean`, `research/web/math-rendering.md`
  (`[R-math]`), `research/lean/millennium-formalisation-status.md` (`[R-mill]`), and
  `openspec/changes/lean-local-experts-runtime/design.md` (`[D]`, sections D5, D6 and 15).

## 1. Decisions

| # | Decision | Why |
|---|---|---|
| W1 | **One static HTML page per problem** at `/p/<id>/`, generated at build time. The Flutter board stays as the home page and links to it | Links, search engines, screen readers and long reading all work without the Flutter engine (section 7) |
| W2 | The page reads **forwards for trust, then backwards for process**: statement, trust box, explanation, Lean, then the process starting from the final check and going back | The operator's order. Most visitors stop after the trust box |
| W3 | **Trust-box sentences come from a fixed table**, keyed on data fields. No free text there | The only reliable way to keep a page from overclaiming (section 8) |
| W4 | **A check mark appears only on a Lean declaration**, never on prose or LaTeX | Keeps explanation apart from checked content (section 4) |
| W5 | **Both views of the process, one data set**: a story (timeline, newest first) and a lemma outline (nested list). Dead ends live in the story and in a "Tried and dropped" list, never inside the outline of the final proof | Section 5 |
| W6 | **A snapshot is a git commit.** Its Lean files are published as content-addressed text files and loaded only when opened. "Continue from here" is a commit id and four commands | No server, no in-browser Lean |
| W7 | **The Flame scene stays on the board as an overview and does not become the lemma tree.** The lemma tree is an HTML list first. A Flame view of the same data may come later as an alternative | Section 6 |
| W8 | The page works **with JavaScript off**. A script of at most 5 KB adds comfort only (load a snapshot in place, highlight the paired lemma, copy LaTeX) | Reading and reproducing must not depend on it |
| W9 | The generator is **one Lua script**, run after `flutter build web`, reading files in the repository and git objects. It fails on a shallow clone | Lua is the forge's first tooling language and the checker is already Lua. No cloud build is planned |
| W10 | Progress numbers are shown **with a unit, a definition link and a fixed sentence**, never as a percentage, gauge or bar that fills | Section 8 |

## 2. The reader's path on a phone (390x844)

One column, 16 px text, no sideways scrolling of the page. Code and wide formulas scroll inside
their own box. Every section is a heading with an anchor, so each can be linked.

```
+--------------------------------------+
| < Board        Erdős 1084: easy      |
|                upper bound, plane    |
+--------------------------------------+
| 1 THE PROBLEM                        |
| Put n points in the plane, no two    |
| closer than 1. Count the pairs at    |
| distance exactly 1. The largest      |
| possible count is f_2(n).            |
| Claim: for n >= 1,   f_2(n) < 3n     |
| [LaTeX source]  [Where it comes from]|
+--------------------------------------+
| 2 THE RESULT AND HOW FAR TO TRUST IT |
| Known result. Not first proved here. |
|  o Lean kernel, here: not yet        |
|    (2 of 5 lemmas checked)           |
|  o Lean statement vs source:         |
|    not reviewed by a person          |
|  o Formal proof elsewhere: yes, of a |
|    stronger bound (PALOMAR-...)      |
|  o Accepted by a body: no record     |
| [What do these mean?]                |
+--------------------------------------+
| 3 THE PROOF, EXPLAINED               |
| | Explanation. Written by <model>,   |
| | not checked by Lean. Not reviewed  |
| | by a person.                       |
| Step 1 ...            -> Lean: deg_le|
| Step 2 ...            -> Lean: hull  |
+--------------------------------------+
| 4 THE LEAN CODE                      |
| Statement (trusted file)   [copy]    |
| > Lemma deg_le     checked here      |
| > Lemma hull       has sorry         |
| [Reproduce this check]               |
+--------------------------------------+
| 5 HOW IT GOT HERE (newest first)     |
| [Story] [Lemma outline] [Who did it] |
| 12:40 Check: 2 of 5 lemmas pass      |
| 12:31 Prover 2 landed deg_le         |
| 12:10 Dead end: induction on n  [+]  |
| 11:52 Plan v2 replaced plan v1  [+]  |
| 11:30 Plan v1 (planner)              |
| [Full process: 47 events]            |
+--------------------------------------+
| Sources, licences, how this page was |
| generated, commit, date              |
+--------------------------------------+
```

The numbers and step names in the wireframe are placeholders, not the state of the proof.

Section by section:

1. **The problem.** Two or three plain sentences, then the formula with every hypothesis of the
   Lean statement. The Lean statement of 1084 has `hn : n ≠ 0` while `lean/problems.json` shows
   only `f_2(n) < 3n` (read): the page must print "for n ≥ 1". A label says the formula is a
   translation and that the Lean statement in part 4 is what gets checked.
2. **The result and how far to trust it.** One headline line, then four independent lines
   (`[D]` D5 and the three questions of `[R-mill]` section 1): checked here; statement reviewed;
   formal proof elsewhere or claimed; accepted. Each line has a "what does this mean" note two
   sentences long. For a problem not yet proved the headline says so first.
3. **The proof, explained.** Steps in LaTeX and prose, each linked to its Lean lemma (section 4).
   Absent until someone writes it; the page then says "No explanation has been written yet".
4. **The Lean code.** The trusted statement first, then one collapsed block per lemma with its
   own check result, then the reproduction box: toolchain, Mathlib revision, commit, statement
   hash, axioms, and the commands.
5. **How it got here.** Section 5 of this file.

What each audience needs, and where it finds it:

| Audience | Needs | Gets it from |
|---|---|---|
| Curious visitor | What the problem is; whether it is solved; whether this site solved it; a sense of how agents worked | Parts 1 and 2, the step headings of part 3, the first screen of the story. No Lean needed |
| Mathematician who doubts it | The exact Lean statement and definitions next to the source; who compared them; the axioms; whether the explanation matches the Lean; what was proved before and by whom | Parts 2 and 4, the definitions file, the source link pinned to a commit, the step-to-lemma links, the "explanation is stale" warning |
| Researcher who reproduces it | Commit, toolchain, Mathlib revision, commands, expected output; the plan history; which model did what at what cost; a commit to restart from | The reproduction box, the full process page, per-event commit ids, the raw journal files |

## 3. Honest wording comes from a table

The generator builds part 2 from fields only. Additions to `[D]` D5 that this page needs:

- `novelty`: `known-result` or `open-problem`, with `noveltySource` (a URL or citation).
- `external[].relation`: `same`, `stronger`, `weaker` or `related` to our statement.
- `hypotheses`: one plain line listing what the Lean statement assumes, or the LaTeX carries them.

| Condition | Sentence |
|---|---|
| `novelty = known-result` | "Known result. It was not first proved here." Always the first line |
| `novelty = open-problem`, not checked | "Open problem. Not proved here." |
| `check.level = kernel-checked` | "The Lean kernel accepted a proof of the Lean statement below, here, on <date>." |
| ... and `statement.fidelity != approved` | "No person has confirmed that the Lean statement says what the source says. Until someone does, this does not settle the problem." Shown at the same size, directly under the line above |
| `check.level = has-sorry` | "Not proved here. The proof still has gaps." |
| `check.level = extra-axioms` | "Not counted as proved: it relies on <axioms>." |
| `check.level = stale` | "The last check is out of date." |
| `external` formal proof, `evidence: opened` | "A formal proof of <the same / a stronger / a weaker / a related> statement exists elsewhere: <by>, <system>, <date>. It was not rebuilt here." |
| `external` claim | "Claimed by <who> on <date>." |
| `external` acceptance | "Accepted by <body> on <date>." Otherwise: "No acceptance by a prize or review body is recorded here." |
| `evidence: summary-only` | No line. It appears under "Leads we could not open" |

Rules the generator enforces, each with a test over every combination of fields:

- The word "proved" without "not" appears only when `check.level = kernel-checked`.
- "first", "solved", "breakthrough" and "settles" never appear in generated text.
- The status colour never appears without its words.
- The page title and the `<meta name="description">` use the headline sentence, so a search
  result cannot say more than the page.

## 4. LaTeX beside Lean

**Where the explanation lives.** One file per problem, `lean/explain/<id>.md`, in the repository:

```
---
proofFile: LeanBoard/Proofs/Erdos1084EasyUpperD2.lean
proofSha256: <hash the text was written against>
writtenBy: {kind: model | person, name: <model or person>}
---
## Step 1: no point has more than six neighbours at distance 1
lean: Erdos1084.<lemma name>
<prose with $...$ LaTeX>
```

- **Who writes it.** An agent drafts it after a lemma lands (the Librarian role of `[D]` 15.2 is
  the closest fit; inference). A person may rewrite it. The file records which.
- **Who vouches for it.** Nobody by default. A person's review is an entry in
  `lean/reviews.json` for the explanation file and its hash, the same mechanism the statement
  review already uses (read: `scripts/export_problems.dart`).
- **Stale text.** If `proofSha256` differs from the current proof file, the page says "This
  explanation was written for an earlier version of the proof" above the steps.
- **Build checks.** Every `lean:` name must be a declaration in the problem's proof. Every
  formula must parse. A step with no `lean:` line is labelled "No Lean lemma for this step".

**How a step links to its lemma.** Each step ends in one line: the lemma name, its check result
in words, and a link to `#lemma-<name>` in part 4. Each Lean lemma links back to `#step-<n>`.
On a phone the two are not side by side; they are one tap apart. At 900 px and wider they sit
in two columns.

**Keeping explanation apart from checked content.**

- Two block types that never mix. Explanation: prose font, a left rule, and the label
  "Explanation, not checked by Lean" on every block, not once at the top. Lean: monospace, and
  the label "Checked here by the Lean kernel" or "Not checked: has gaps" per lemma.
- Check marks and the status colour attach to Lean blocks only (W4).
- The byline of the explanation is always visible: who wrote it, whether a person reviewed it.
- The labels are text, so a screen reader announces them. Each block is a `<section>` with an
  accessible name.

**Rendering.** Formulas become MathML at build time (Temml, as `[R-math]` proposes for the
fallback case), so the page ships no maths library. Each formula keeps its LaTeX source in a
"LaTeX source" disclosure and a plain-words `spoken` line, because VoiceOver and TalkBack
support for visible MathML is unverified (`[R-math]`). Temml is a new development dependency
and needs the operator's yes. Without it, version 1 prints the LaTeX source in a code box
beside the plain words. Lean code uses the system monospace stack in version 1; the bundled
JuliaMono subset and build-time highlighting of `[R-math]` come later.

## 5. Walking backwards

**Both views, from the same events.**

- **Story** (default on a phone): events newest first, starting at the final check. Each event
  has a "what led to this" link to its parent, so a reader can walk back one step at a time
  without scrolling a long list.
- **Lemma outline**: a nested list of the current plan. Each lemma shows its check result, who
  landed it, how many attempts it took, and "History" (the story filtered to that lemma).
- **Who did it**: one table per problem: role, model, where it ran, lemmas landed, attempts,
  tokens. Above it: "The Lean kernel decides what is accepted. This table records who produced
  the text."

**What each kind of event looks like.**

| Event | Shown as |
|---|---|
| Plan | "Plan v2 by <role, model>: 5 lemmas". Opens to the lemma list |
| Changed plan | "Plan v2 replaced plan v1: 2 lemmas kept, 1 dropped, 3 added", with the reason as recorded. The lists are compared at build time |
| Attempt that landed | "<role, model> landed <lemma> after 3 rounds", with the commit |
| Dead end | The words "Dead end", a one-line summary, the blocker class, the attempts spent. Collapsed by default, never hidden. Also listed under "Tried and dropped" below the outline |
| Hand-off | "<from role> to <to role>: <lemma>". Folded into the next event unless it failed or waited long |
| Check | "Check: 2 of 5 lemmas pass", with the checker's level |
| Statement change | Always expanded and marked, because it changes what is being proved |
| Person's action | Review, approval or edit, with the name the operator chooses to publish |

Events are grouped by plan version; older versions are collapsed. The main page shows at most
30 events and links to `/p/<id>/process/` for all of them.

**Opening a snapshot and continuing from it.** Every event that has a commit shows:

```
Lean at this point: Proofs/Erdos1084EasyUpperD2.lean   [open]
Commit 4f5e2ad   Check then: has gaps (3 open)
Continue from here:
  git switch -c continue-1084 4f5e2ad
  cd lean && lake exe cache get && lake build
  lua scripts/check_proofs.lua
```

"Open" fetches `/blob/<git-blob-id>.txt` and shows it in place; without JavaScript it is a plain
link to that text file. If the repository is public the commit id also links to it. Nothing on
the site runs Lean.

**Not shown.** Prompts, model transcripts and per-round edits. `[D]` 15.5 forbids proof text
and prompts in telemetry, so everything textual on the page comes from committed files, never
from spans. Whether transcripts are ever published is the operator's call.

## 6. The Flame graph scene

Read in `lib/src/proof_graph.dart`: Mathlib at the centre, problems on a ring, edges from
`dependsOn`, pulses coloured by status, nothing tappable, no semantics, endless animation.

- **Can it become the lemma tree?** Technically yes: `GraphLayout` is pure and takes nodes and
  edges, so a layered layout over lemmas is a small change. **It should not be the lemma tree
  a reader depends on.** A ring holds about 20 nodes at 360 px (inference). Text drawn on a
  canvas cannot be selected, searched, linked or read aloud. Putting Flutter inside the
  problem page would make every reader download the engine.
- **Decision.** The outline in section 5 is the lemma tree. The scene stays on the board as
  the overview of problems. Later it may get a second mode drawing one problem's lemmas from
  the same `tree` data, opened from the board, where each node tap goes to
  `/p/<id>/#lemma-<name>`.
- **What the scene must do for people who cannot see or use it.**
  - Carry no information that is not also in the list below it. Today that holds for status;
    it must stay true.
  - Be one labelled, skippable item for assistive technology: "Picture of the N problems and
    their status. The list below says the same." Call `ensureSemantics()` on web (`[R-math]`).
  - Stop the pulses when the system asks for reduced motion, and offer a pause control.
  - Never be the only way to reach a problem: the board gets a static twin, `/problems/`, a
    plain HTML list of every problem with its headline sentence, linked from a `<noscript>`
    block and from the sitemap.

## 7. Data, files and caching

**Flutter for everything, or a static page per problem?**

| | Everything in Flutter | Static page per problem |
|---|---|---|
| A link to one lemma or event | Needs URL routing built in the app; today there is none (read: `Navigator.push`) | An anchor |
| Search engines | See a canvas | See text, a title and a description |
| Screen readers | Off until enabled; maths needs hand-written labels (`[R-math]`) | Headings, lists, `<details>`, MathML plus a spoken line |
| Long reading, selecting, find in page, printing | Weak on a canvas | Native |
| First load on a phone | The engine, several MB (estimate, unmeasured) | Tens of KB (budget) |
| Lean symbols | Missing glyphs fetched from a font host at run time (`[R-math]`, inference) | The browser falls back to system fonts locally |
| Animation, the graph | Strong | Not needed for reading |
| Cost | One code base | A second renderer; wording must be shared (W3 puts it in the generator) |

**Recommendation: static pages for problems; Flutter and Flame for the board.** The board's
tile opens `/p/<id>/`. The Flutter `ProblemPage` stays for non-web builds and prints the same
generated sentences, exported into `assets/problems.json` as `trustLines`, so the two views
cannot disagree.

**Files generated at build time** into `build/web/`, after `flutter build web`:

| Path | Holds | Budget (compressed) | Cache |
|---|---|---|---|
| `/p/<id>/index.html` | Parts 1 to 4, the outline, the newest 30 events | 60 KB; lemma proofs move to blobs above that | Revalidate each visit |
| `/p/<id>/process/index.html` | Every event, grouped by plan version; one page per plan version above 300 events | 150 KB a page | Revalidate |
| `/p/<id>/process.json` | The same events as data, for researchers and a later Flame view | 200 KB | Revalidate |
| `/blob/<git-blob-id>.txt` | One Lean file as it was at one commit. Shared across events and problems | 50 KB each, typical | One year, immutable |
| `/problems/index.html`, `/sitemap.xml` | The static list and the map | 20 KB | Revalidate |
| `/site.css`, `/site.js` | Shared style and the optional script | 10 KB and 5 KB | Revalidate |

- **Inputs, all from the repository:** `assets/problems.json`, `lean/check-report.json`,
  `lean/reviews.json`, `lean/explain/<id>.md`, `lean/journal/<problem>/` and git objects for
  old file versions (`git show <commit>:<path>`). No network at build time.
- **Only what is opened is loaded.** The main page fetches nothing else until a tap. Blobs and
  the full process page load on demand.
- **Only meaningful snapshots are published:** events of kind plan, landed, dead end, check and
  statement change. Not every repair round.
- **Routing.** `wrangler.jsonc` sends unknown paths to the Flutter app (read:
  `not_found_handling: single-page-application`). A real file wins, so `/p/<id>/` serves the
  static page. A mistyped problem URL shows the board, which is acceptable.
- **Caching.** A `_headers` file in the assets directory sets the long lifetime for `/blob/*`.
  Unverified: that Workers static assets honour `_headers` for this, that `.txt` is served as
  UTF-8, and the file-count limit of the plan in use. Check all three with `wrangler dev`.
- **Privacy.** Git author strings, host names and file paths outside `lean/` are never
  published. People and models are named only as the journal's `actor` field names them.

## 8. Honest presentation

- **Not first.** `novelty` puts "Known result. It was not first proved here." first on the
  page and in the search description. The site never uses a count of "problems solved"; the
  board counts "checked here".
- **A number is not a probability.** Any progress value is printed as a count with its unit
  ("2 of 5 planned lemmas checked"), next to: "This counts recorded work. It is not a chance
  of success, and a plan can be wrong." No percent sign, no dial, no bar that fills. When a
  plan change lowers the value, the story shows the drop.
- **A checked proof of an unreviewed statement.** The two sentences of section 3 are always
  shown together at equal weight. The board's green "Proved" colour is used only with the
  words "checked here"; the unreviewed state adds a second, differently worded label.
- **Training exposure.** The journal for 1084 says the agents were told not to look for
  existing proofs and may still have seen one in training (read). The process section prints
  that sentence as written.

**Erdős 1084, part 2 as it would read today** (fields from `lean/problems.json` and the
statement file, read; I did not open the upstream or the registry entry):

```
Known result. It was not first proved here.
- Not proved here yet. The proof still has gaps.
- No person has confirmed that the Lean statement says what the source says.
- A formal proof of a stronger statement, f_2(n) < 3n - c*sqrt(n), exists
  elsewhere: registry entry PALOMAR-2026-12-13-000011, Lean 4, linked from
  google-deepmind/formal-conjectures. It was not rebuilt here. It implies
  the bound on this page.
- No acceptance by a prize or review body is recorded here.
Why do it again? This problem is a test of agents working together.
```

Before this can be published, the registry entry needs a real `external` record: who, date,
URL, `relation: stronger`, and `evidence: opened` by someone who read it. Today it is only a
sentence in `notes`, which by `[D]` D5 must not become a badge. Until then the line reads
"Lead we could not open".

## 9. What this page needs from the sibling designs

**From `journal.md`.** Per problem, readable from the working tree with no network:

| Field | Needed for |
|---|---|
| `id` (stable, URL-safe), `at` (UTC), `kind` (plan, attempt, landed, dead-end, handoff, check, review, statement-change) | The story |
| `parent` (the event this one continued from) | Walking back; telling a dead end from the final path |
| `commit` and `files[{path, git blob id}]` | Snapshots and blobs. The blob id is what `journal.md` J4 already stores, so the site names its text files by it |
| `planVersion`, and for a plan the lemma list with `dependsOn` | The outline and plan comparison |
| `lemma` as a **declaration name** | Step-to-lemma links. `[D]` 15.5 numbers lemmas in telemetry, so the journal must keep the number-to-name map in a committed file |
| `actor {kind: model, person or script; role; model; tier; where}` | Who did it |
| `outcome`, `blockerClass`, `rounds`, token counts, wall time | Dead ends and cost |
| `summary`: one public sentence, at most 200 characters; `reason` on a dead end or plan change | The only free text shown per event |
| `traceId`, `spanId` | Joining to `spans.jsonl` for researchers |

**Checked against `journal.md` as it stood when I finished** (read: its sections 0, 2 and 4.1; it
may have changed since). The page's "events" are that file's spans, read from every `*.jsonl`
under `lean/journal/<problem>/`:

| This page | `journal.md` |
|---|---|
| plan, attempt or landed, dead end, hand-off, check | `lean.plan`, `lean.prove` with `lean.outcome`, `lean.decision`, `agent.handoff`, `lean.check` |
| snapshot, `parent` | `lean.snapshot` with `lean.snapshot.blobs` and `lean.snapshot.parent` |
| `summary`, `reason` | `pub.*` text, which is written for publication |
| `actor` | `invoke_agent <role>` and the `gen_ai.*` attributes; `human.input` for a person |
| Cost | One span per sub-agent job, not per model call, so the page says "per job" |

Still missing for the page: a **declaration name** for `lean.lemma.id` in the public tier, a
span for a **statement change**, and the lemma list with intended dependencies on `lean.plan`.

Questions for the journal designer: are snapshots on a branch that is merged, so the commits stay
reachable from `main`? Does every event name exactly one commit?

**From `centicolons.md`.**

| Field | Needed for |
|---|---|
| `values[{name, value, unit, definition}]` per problem and per commit | Printing each number with its unit; a history along the story |
| `formulaVersion` and a URL for the definition | The "what is this" link |
| Whether a value can fall, whether it has a maximum, whether it is comparable across problems | Whether the board may sort by it (default: it may not) and whether "of N" may be printed |
| A one-sentence plain definition per value | The label |

The page shows each value as its own line. It never combines them and never converts one to a
percentage.

**From the checker** (`scripts/check_proofs.lua`, neither sibling): a per-declaration result
for each problem, `{decl, file, line, endLine, level, axioms, uses[]}`, so each lemma can carry
its own label and the outline can show real dependencies instead of the plan's intended ones.

## 10. Versions

**Version 1: one honest page per problem.**

Builds: the generator; `/p/<id>/` for all six problems with parts 1, 2 and 4, the reproduction
box, and a story made only from the commits that touched the problem's Lean files (date, commit
id, check level then, link to the blob); `/problems/`; the board tile linking to the page; the
`novelty` and `external` fields in `lean/problems.json`; the sentence table and its tests.

Exit criteria:

1. Every problem in `assets/problems.json` has a page; the build fails otherwise.
2. With JavaScript off at 390x844, the example and the 1084 pages show their parts in order,
   and the page body does not scroll sideways. A person checks this in a browser.
3. The sentence-table test covers every field combination and the banned words.
4. The 1084 page shows "Known result. It was not first proved here." as its first trust line
   and in its description.
5. Every blob's `git hash-object` id equals its file name, and every snapshot link resolves.
6. No request leaves the site's own origin. HTML plus CSS for one page is under 100 KB.
7. Headings form one outline; every formula has plain words beside it.
8. `flutter analyze`, `flutter test` and the export gate still pass.

**Version 2: explanation and journal.** `lean/explain/<id>.md` with step-to-lemma links and the
stale warning; the story, outline, dead ends, plan changes and "who did it" from the journal;
per-lemma check results; progress values from `centicolons.md`. Exit: on the 1084 page a reader
can go from the final check back to plan v1 by "what led to this" links alone, and open the
Lean file at each stop.

**Version 3: comfort.** MathML if not already in, bundled Lean font, build-time highlighting,
two columns on wide screens, reduced-motion and semantics work on the Flame scene.

**Later.** A Flame lemma-tree mode; pages for problems with thousands of lemmas (outline
collapsed by depth, process split by plan version); a person's screen-reader pass.

## 11. Left out

- Running Lean in the browser, or a "continue" button that starts agents. No server.
- Prompts, transcripts and per-round replays.
- Comments, accounts, site search, live updates, translations.
- Verso Blueprint. It links exposition to declarations and draws a dependency graph
  (`[R-math]`), but it has its own toolchain pin, an unverified licence, and no place for the
  trust lines or the process. Revisit if the hand-written explanation format becomes a burden.
- A page per snapshot. A text file and a commit id are enough to start.
- Charts of cost or speed. The table in "Who did it" is enough until there is more than one
  finished problem.

## 12. Questions only the operator can answer

1. **Is the repository public, or will it be?** If yes, commit ids link to it. If no, the
   blobs on the site are the only public copy of intermediate work.
2. **May intermediate and failed work be published at all,** including dead ends and the
   models' one-line summaries? And prompts or transcripts, ever?
3. **How are people named** on the page (statement reviewer, explanation reviewer, operator):
   real name, handle, or "a person"?
4. **Are model and vendor names shown,** with token counts?
5. **Who opens the registry entry** PALOMAR-2026-12-13-000011 and records who, when and the
   URL, so the 1084 page may show it as "formal proof elsewhere"?
6. **Who reviews an agent-written explanation,** and may one be published unreviewed with the
   label "not reviewed by a person"?
7. **May Temml be added** as a build-time development dependency? Without it, version 1 shows
   LaTeX source beside plain words.
8. **Do builds stay local** on a full clone? Connecting Workers Builds later would break the
   git-based snapshot export unless the blobs are committed.
9. **Is "Known result. It was not first proved here." the wording you want** as the first line
   for every known result, including the Millennium problems that others have claimed?
