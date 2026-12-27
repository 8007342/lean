# 5. Filing a bug

## 5.1 The button

- **Where:** at the foot of the claim, at the foot of every step and sub-step that has Lean or a picture, under every rendered
  picture and loop, and once at the end of the page ("Something wrong on this page?"). Always there.
- **How it looks:** a small flag sign and the words "Report a problem with this step", in the soft text colour, with a dotted
  underline. No border and no fill until it is opened. It is quieter than every link around it, and a reader who looks for it finds it
  in the same place on every step. On a page whose statement no person has read it looks the same: the loud invitation there is
  Human Needed.
- **What it is:** a `<details>`. It opens in place, without a script, and shows the kinds as links:

| Kind | Link text | Form |
|---|---|---|
| `statement` | **This statement does not match**: the Lean says something else than the words | `statement-mismatch.yml` |
| `explanation` | The explanation or an example is wrong | `page-problem.yml` |
| `picture` | A picture or an animation is wrong | `page-problem.yml` |
| `reading` | "How to read the Lean" is wrong | `page-problem.yml` |
| `credit` | A credit is missing or wrong | `page-problem.yml` |
| `broken` | The page is broken or hard to use | `page-problem.yml` |

  "This statement does not match" is first and bold: it is the report that matters most. Under a picture only `picture` and `credit`
  are offered. Below the list: one sentence on what is sent, and "No GitHub account?" (5.5).

## 5.2 The forms

Drafts: `data/issue-templates/statement-mismatch.yml` and `data/issue-templates/page-problem.yml`. They go to `.github/ISSUE_TEMPLATE/`.
Two forms and not one: a form's `labels:` are applied for every reporter, labels in an address are not; and the questions differ.

A filing needs **one** field from the reader: what differs. Everything else is filled in by the page or is optional.

## 5.3 What makes a filing stronger

The form says this in its labels, and triage uses the same ladder:

| Level | The reader gave | Label added in triage |
|---|---|---|
| 1 | What differs, in words | `needs-example` |
| 2 | A value where the Lean and the mathematics give different answers | `has-example` |
| 3 | A few lines of Lean that show it | `has-lean` |
| 4 | **A proposed fix** (optional): the statement, sentence, number or credit as it should be | `has-fix` |
| 5 | A fix that Lean accepts, said with versions | `fix-checked` |

A proposed fix is never required. The page says: "A proposed fix is optional. It makes your report stronger."
A report at level 1 is still looked at. A report is never closed for being weak, only for being answered.

## 5.4 What the page fills in, and what is public

The link is an address of the form
`https://github.com/8007342/lean/issues/new?template=statement-mismatch.yml&title=…&theorem=…&where=…&version=…`, built by the
build (`scripts/proof-report.mjs`), not by a script in the browser:

| Field | Value | Example |
|---|---|---|
| `title` | The form's prefix and the id | `Statement does not match: example-exists-prime-ge` |
| `theorem` | Id and title | `example-exists-prime-ge: Example: the primes never run out` |
| `where` | The place and its address | `Step 2c, It is at least n: https://lean.tlatoani.net/p/example-exists-prime-ge/#proof-2c` |
| `version` | The commit of the page build; for `statement`, also the SHA-256 of the statement and of each definition it rests on, as Human Needed sends them | `commit cbec400 · statement a3c79825… · 0 definitions` |
| `kind` | For `page-problem.yml` | `picture wrong` |

- The address holds nothing about the reader: no time, no browser, no place in the path, no stored choice.
- **Nothing is sent until the reader presses "Submit" on GitHub.** The page sends nothing by itself and loads nothing from GitHub.
- The opened fold says: "This opens a form on GitHub. **The issue is public, and so is your GitHub name.**"
- An address stays below 4,000 characters (the rule of Human Needed). The hashes of many definitions are cut first, and the fold says so.

## 5.5 Without GitHub

The fold ends with "No GitHub account?". It opens a block with the same facts as plain text in a `<textarea readonly>`
(theorem, place, version, kind, and the line "What differs:"), and a "Copy" button where there is a script.
Where the text is to be sent is **decision D3 for the operator**. Until it is made the block says: "Copy this text and give it to
somebody who has a GitHub account. A second way to reach us is planned." The site shows an address as text, never as a `mailto:` link
alone, and never says that something was sent.

## 5.6 What happens to a report

- Reports are triaged on GitHub. Only a person, or an agent on the operator's order, changes the site because of one.
- `lean/reports.json` (new, kept by hand like `lean/reviews.json`): one entry for each report that concerns a theorem:
  `{ "issue": 123, "theorem": "…", "where": "proof-2c", "kind": "statement", "state": "open" | "fixed" | "not-a-problem", "note": "…" }`.
- A theorem page shows in "How far to trust it", from that file: "1 open report about this statement", with the link. An open report of
  kind `statement` is shown on the claim itself, yellow, in the look of "Easy to miss". **The site does not hide that somebody doubts it.**
- A statement that is wrong is never changed to fit its proof (`CLAUDE.md`, section 3). A fix is a new locked statement, recorded with
  `--lock`, and a new proof. The old page says what was wrong and names who found it, if they agreed to be named (`plan/prior-art.md`, rule 6).
- A report about a credit follows `plan/prior-art.md`, section 0.

## 5.7 How this differs from Human Needed

| | Human Needed | Report a problem |
|---|---|---|
| Who starts it | We ask | The reader decides |
| What is read | The whole statement, card by card | One thing that looked wrong |
| About | The statement and its definitions only | Anything: statement, words, example, picture, animation, credit, page |
| Answers | Yes, no, not sure, for every card | One observation |
| Counts as "read by a person" | Yes, for exactly these hashes, once a person adds it to `lean/reviews.json` | **Never** |
| Loudness | The menu, the trust list, a coloured chip | A quiet link at every step |
| A "no" there | Leads to the same triage as a report of kind `statement` | |

The report fold links to Human Needed: "Want to check the whole statement, question by question?" And the end page of Human Needed
keeps its own form. The two forms share the fields `theorem`, `credit` and the hashes.
