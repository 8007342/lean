# Lean Progress Board

## ADDED Requirements

### Requirement: Human Needed in the menu
The site menu SHALL have the item "Human Needed" directly after Home, linking to `/human-needed/`, with the number of
statements with a checked proof that no person has read.

#### Scenario: nothing read yet
- **WHEN** 25 statements have a checked proof and none has a valid review
- **THEN** the item's small line is "25 waiting for a reader"

#### Scenario: everything read
- **WHEN** every statement with a checked proof has a valid review
- **THEN** the small line is "all 25 read"

#### Scenario: on a page below it
- **WHEN** a reader is on `/human-needed/example-exists-prime-ge/compare/`
- **THEN** the menu item has `aria-current="true"`, and on `/human-needed/` it has `aria-current="page"`

### Requirement: A menu that does not grow
The menu of a page SHALL name only the theorems of the group that the page belongs to. Every other group SHALL be one
link, with its count, to its list on `/problems/`. So a page SHALL NOT grow with the number of theorems in other groups.
`/problems/` SHALL name every theorem and problem once, each in its group.

#### Scenario: a page of no group
- **WHEN** a hundred theorems are added to any group
- **THEN** the menu on the home page and on every Human Needed page changes only in its counts

#### Scenario: without a script
- **WHEN** a reader without JavaScript follows a group in the menu
- **THEN** they arrive at the list of that group on `/problems/`

#### Scenario: with a script
- **WHEN** a reader opens a group in the menu
- **THEN** its names appear in the menu, taken from `/problems/`, which is loaded at most once for each page; the page does not move and the
  focus stays where it was

#### Scenario: find a theorem
- **WHEN** a reader types into "Find a theorem"
- **THEN** all theorems of all groups are searched, and the number found is announced

#### Scenario: the list does not load
- **WHEN** `/problems/` cannot be loaded
- **THEN** each group still holds a link to its list, and the search says that the list did not load instead of a number

### Requirement: Landing page for people who know nothing about the project
`/human-needed/` SHALL say what is wanted, what a reader would do and how long the reading is, before any list. It
SHALL use the copy of the design, with all numbers computed by the build.

#### Scenario: short introduction
- **WHEN** the page is built
- **THEN** the text from the `h1` to the count of statements read has at most 120 words

#### Scenario: honest facts in the introduction
- **WHEN** no statement has been read
- **THEN** the text before the button says that the theorems were known and why we start with those, that AI wrote the proofs, that Lean cannot tell
  whether the translation says what is meant, that "0 of 25" have been read, and that a GitHub account is needed

#### Scenario: the easy one
- **WHEN** statements of level `school` still wait
- **THEN** the primary button reads "Try an easy one" and leads to the first of them in the order of the guide

### Requirement: What is waiting and what is done
The landing page SHALL list every statement with a checked proof exactly once: under "What is waiting", grouped by
level in the order school, degree, field, or under "Done" with the date of its review. "Done" SHALL be there only when
it has an entry. The link to people's public answers SHALL always be there.

#### Scenario: first visit
- **WHEN** the page is opened without reviews
- **THEN** only the first group is open, each group shows how many wait, and there is no heading "Done"

#### Scenario: a statement was read
- **WHEN** `lean/reviews.json` holds a review for the current hashes of a statement and its definitions
- **THEN** the statement is under "Done" with its date and not under "What is waiting"

#### Scenario: a statement changed after its review
- **WHEN** the hash in the review is not the locked one
- **THEN** the statement is under "What is waiting"

### Requirement: One statement, three steps
Every statement with a checked proof SHALL have the pages `/human-needed/<id>/` (claim), `/human-needed/<id>/compare/`
(Lean, piece by piece), `/human-needed/<id>/answer/` (the first question, one page for each) and `/human-needed/<id>/send/` (sending). `/human-needed/thanks/` SHALL say what
happens with an answer.

#### Scenario: finding the way
- **WHEN** a reader opens any of these pages directly
- **THEN** it shows a link to all statements, the three steps as links with the current one marked `aria-current="step"`,
  and the title of the theorem

#### Scenario: sent a link to step 1
- **WHEN** a reader who has not seen the landing page opens `/human-needed/<id>/`
- **THEN** the page says in a few sentences what Lean checked, what nobody has checked, and that no Lean is needed

#### Scenario: comparing
- **WHEN** a reader opens step 2
- **THEN** the exact claim in words, every piece of the Lean statement with its explanation, every definition it uses
  and every known trap are visible without opening anything

#### Scenario: signs explained first for beginners
- **WHEN** a reader opens step 2 of a statement of level `school`
- **THEN** "What do the signs mean?" is open and stands before the pieces; for the other levels it is closed

### Requirement: One primary action and no jumps
Each Human Needed page SHALL have exactly one primary button. No link inside its `<main>` SHALL lead to a place on the
same page or inside another Human Needed page.

#### Scenario: checking the built pages
- **WHEN** the pages are built
- **THEN** each `<main>` holds one element of class `btn go`, and no `href` in it starts with `#` or matches `/human-needed/…#…`

### Requirement: Level and reading time
Each entry of `lean/review-guide.json` SHALL have a level: `school`, `degree` or `field`. The reading time SHALL be
computed by the rule in the guide's `reading` field (words per minute, seconds per line of Lean, rounded up) and shown as
"about". Step 1 SHALL say that it is estimated from the length.

#### Scenario: computing the time
- **WHEN** an entry has 377 words and 7 lines of Lean, at 100 words a minute, 30 seconds a line and steps of 5 minutes
- **THEN** the page says "About 10 minutes of reading"

#### Scenario: a missing level
- **WHEN** an entry has no level or an unknown one
- **THEN** the build fails and names the entry

### Requirement: Answers stay with the reader
The pages SHALL have no `<form>` and no tracking, and SHALL NOT send what a reader chooses. Choices SHALL be kept only in
the open tab, for the same statement and fingerprint, and SHALL be cleared on the thanks page.

#### Scenario: after the thanks page
- **WHEN** a reader opens the thanks page and then goes back to the end of step 3
- **THEN** no answer and no text is filled in

### Requirement: Sending an answer
The end of step 3 SHALL offer the prefilled GitHub issue and a plain text to copy, both with the commit and the hashes.
The text SHALL hold every question, and the issue the number and title of each. The page SHALL say before the button that
an answer is public, and that an answer counts for the exact text only.

#### Scenario: answering in place
- **WHEN** a reader with JavaScript answers "No" to question 2 and at the end writes something under "Anything to add?"
- **THEN** the address of the button and the text to copy both hold that answer and that text, and nothing has been sent

#### Scenario: a long text
- **WHEN** the text would make the address longer than 4,000 characters
- **THEN** the address gets only its beginning, the page says so, and the text to copy holds all of it

#### Scenario: without JavaScript
- **WHEN** a reader without JavaScript opens a question or the end
- **THEN** no field is shown, a link leads to the next question, and the end says to write the answers on GitHub

#### Scenario: the link to GitHub
- **WHEN** a reader presses "Answer on GitHub (new tab)"
- **THEN** the issue form opens with theorem, commit, hash and the titles of the questions filled in, and nothing has been sent

#### Scenario: no account
- **WHEN** a reader opens "No GitHub account?", which stands beside or directly below the button
- **THEN** the page shows the plain text with the chosen answers and whom to send it to: the `contact` of the guide if there is one,
  otherwise it says that GitHub is the only other way

#### Scenario: a step back
- **WHEN** a reader has answered a question, goes back to step 2 and returns to step 3 in the same tab
- **THEN** the answers are still there

#### Scenario: storage is refused
- **WHEN** the browser refuses to keep data for the tab
- **THEN** the page works as before, without an error

### Requirement: Old review links keep working
`/review/` SHALL redirect permanently to `/human-needed/`. An old address `/review/#<id>` SHALL lead to that statement.

#### Scenario: an old link to a statement
- **WHEN** a browser with JavaScript opens `/review/#mertens-third`
- **THEN** it ends at `/human-needed/mertens-third/`

#### Scenario: an old link without JavaScript
- **WHEN** a browser without JavaScript opens `/review/#mertens-third`
- **THEN** it ends on the landing page, where the row of that statement has the id `mertens-third` and links to its page

#### Scenario: links on the site
- **WHEN** the site is built
- **THEN** no page links to `/review/`, and each badge links to `/human-needed/<id>/`

### Requirement: Human Needed without JavaScript
All reading, choosing and sending on the Human Needed pages SHALL work without JavaScript, on a screen 320 px wide
without sideways scrolling of the page.

#### Scenario: script switched off
- **WHEN** a reader without JavaScript goes from the landing page to step 3
- **THEN** every group opens, every step loads, and neither the button "Copy the text" nor an answer field is shown
