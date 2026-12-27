## ADDED Requirements

### Requirement: R01 A report link at the claim and at every step
Every theorem page SHALL have a `<details>` with the summary "Report a problem with …" at the foot of the claim, at the foot of every step and sub-step, under every rendered picture and loop, and once at the end of the page. It SHALL work without a script.

#### Scenario: Present everywhere
- **WHEN** the test reads any built theorem page
- **THEN** the number of report folds is at least the number of steps and sub-steps plus two

#### Scenario: Quiet
- **WHEN** the fold is closed
- **THEN** its summary has the soft text colour, no border and no fill, a contrast of at least 4.5, and a target of at least 44 × 44 px

#### Scenario: The same for every theorem
- **WHEN** a statement has been read by a person, or has not
- **THEN** the report fold looks the same and stands in the same places

### Requirement: R02 The kinds of report
The open fold SHALL offer these kinds as links, in this order: "This statement does not match" (bold), the explanation or an example is wrong, a picture or an animation is wrong, "How to read the Lean" is wrong, a credit is missing or wrong, the page is broken or hard to use. Under a picture only the picture and credit kinds SHALL be offered.

#### Scenario: The first kind
- **WHEN** a reader opens the fold at the claim
- **THEN** the first link reads "This statement does not match" and leads to the form `statement-mismatch.yml`

### Requirement: R03 Two issue forms
The repository SHALL have the GitHub issue forms `.github/ISSUE_TEMPLATE/statement-mismatch.yml` and `page-problem.yml`, as drafted in `data/issue-templates/`. In each, only the field "what differs" SHALL be required from the reader. The existing form `statement-review.yml` SHALL stay unchanged.

#### Scenario: The forms are valid
- **WHEN** the test parses the two files
- **THEN** each has `name`, `description`, `body`, unique field ids, and exactly the field `differs` with `required: true` besides fields that the page fills in

### Requirement: R04 A proposed fix is optional and makes a report stronger
Both forms SHALL have an optional field for a proposed fix, labelled so that the reader sees that it is optional and that it makes the report stronger. The statement form SHALL also have optional fields for a value where the two sides differ and for Lean that shows it.

#### Scenario: A report without a fix
- **WHEN** a reader fills in only what differs and submits
- **THEN** GitHub accepts the issue

#### Scenario: The ladder is written down
- **WHEN** a maintainer triages reports
- **THEN** `plan/reports.md` gives the labels `needs-example`, `has-example`, `has-lean`, `has-fix`, `fix-checked` and what each means, as in design 5.3

### Requirement: R05 What the page fills in
Each report link SHALL be built at build time and SHALL prefill: the title, the theorem (id and title), the place (step number and title with the full address of the step), and the version (the commit of the build; for the statement kind also the SHA-256 of the statement and of each definition it rests on, computed as Human Needed computes them). The link SHALL be at most 4,000 characters.

#### Scenario: Step 2c of the first station
- **WHEN** the reader follows "This statement does not match" at step 2c of `example-exists-prime-ge`
- **THEN** the form opens with `where` = "Step 2c, It is at least n: https://lean.tlatoani.net/p/example-exists-prime-ge/#proof-2c" and a `version` that starts with "commit "

#### Scenario: The same hash as Human Needed
- **WHEN** the statement hash in a report link is compared with the one in the Human Needed form of the same theorem and build
- **THEN** they are equal

#### Scenario: Field ids agree
- **WHEN** the test compares the field ids used by `scripts/proof-report.mjs` with those of the two forms
- **THEN** every prefilled id exists in the form

### Requirement: R06 Nothing about the reader
A report link SHALL contain nothing about the reader or the visit, and the page SHALL send nothing before the reader submits the form on GitHub. Report links SHALL have `rel="noopener"` and `referrerpolicy="no-referrer"`.

#### Scenario: The link is the same for everybody
- **WHEN** two readers open the same page of the same build
- **THEN** their report links are equal, character for character

### Requirement: R07 The reader is told what is public
The open fold SHALL say, before the links: "This opens a form on GitHub. The issue is public, and so is your GitHub name."

#### Scenario: Before the first link
- **WHEN** the fold is open
- **THEN** this sentence comes before the links in the reading order

### Requirement: R08 Without GitHub
The open fold SHALL offer "No GitHub account?" with the same facts as plain text in a read-only text field, and a "Copy" button when scripts are on. The page SHALL never say that a report was sent. A contact address SHALL be shown only when `lean/review-guide.json` has one, as text.

#### Scenario: No contact is set
- **WHEN** `contact` in `lean/review-guide.json` is null
- **THEN** the block says "Copy this text and give it to somebody who has a GitHub account." and shows no address

### Requirement: R09 Open reports are shown
The build SHALL read `lean/reports.json`. A theorem page SHALL say in "How far to trust it" how many reports about it are open, with links, and SHALL show an open report of the kind `statement` at the claim in the look of "Easy to miss".

#### Scenario: One open report
- **WHEN** `lean/reports.json` has one entry with `state: "open"`, `kind: "statement"` for a theorem
- **THEN** its page shows "1 open report about this statement" with a link to the issue, at `#result` and at `#statement`

#### Scenario: A report that names no theorem of the board
- **WHEN** an entry names an id that is not in `lean/problems.json`
- **THEN** the build stops

### Requirement: R10 A report is not a review
A report SHALL never count as a statement read by a person. No script SHALL write to `lean/reviews.json` or `lean/reports.json`.

#### Scenario: The count of read statements
- **WHEN** reports exist for a theorem and `lean/reviews.json` has no entry for it
- **THEN** every page still says that no person has read its statement

### Requirement: R11 A wrong statement is not bent
When a report shows that a statement does not match, the statement SHALL be fixed only by a new statement recorded with `--lock` and a new checked proof. The page SHALL then say what was wrong and, if they agreed, who found it.

#### Scenario: The proof no longer fits
- **WHEN** a statement is corrected and its old proof does not prove the new one
- **THEN** the theorem's status is no longer `proved` until `scripts/check_proofs.lua` accepts a new proof

### Requirement: R12 The two ways point at each other
The report fold at the claim SHALL link to the Human Needed page of the theorem with the words "Want to check the whole statement, question by question?". The end page of Human Needed SHALL keep its own form.

#### Scenario: From a report to a review
- **WHEN** a reader follows that link at the claim of `p-in-np`
- **THEN** they are at `/human-needed/p-in-np/`
