## ADDED Requirements

### Requirement: J01 The guided path
The site SHALL have a page `/learn/`, built from `lean/journey.json`, that lists the chapters and their stations in order, names the first station, and offers the side doors of the file. The home page SHALL link to it with one block "New to Lean? Start here." directly after its first picture.

#### Scenario: From the home page
- **WHEN** a reader opens `/` and follows "Start"
- **THEN** they are on `/learn/`, and one more press opens `/p/example-exists-prime-ge/`

#### Scenario: Without a script
- **WHEN** scripts are off
- **THEN** `/learn/` shows all chapters and stations as links, and every station has links to the station before and after

### Requirement: J02 Every theorem is a station, exactly once
Every id of `lean/problems.json` SHALL be a station in exactly one chapter of `lean/journey.json`, and every station that is not marked `coming` SHALL be such an id. No file, page or test SHALL contain the number of theorems as a typed number: it SHALL be counted.

#### Scenario: A theorem without a station
- **WHEN** an id is added to `lean/problems.json` and to no chapter
- **THEN** `node --test scripts/*.test.mjs` fails and names the id

#### Scenario: A coming station becomes real
- **WHEN** a station is marked `coming` and its id is in `lean/problems.json`
- **THEN** the test fails until `coming` is removed

#### Scenario: The count on a page
- **WHEN** a theorem joins the board
- **THEN** every station bar says "Station n of m" with the new m after the next build, and no source file was edited for that

### Requirement: J03 What a new theorem must bring
For every id of `lean/problems.json` there SHALL be: a station (J02); a theme in the inventory with all fields and a signature that keeps the rule of distance (A03, A04); in that theme one item of the kind `hero`, one of the kind `motion` placed at the claim, and one of the kind `scene` or a `noScene` reason; the files `lean/explain/<id>.md` and `lean/proof/<id>.json`. For a theorem added after this change is built, the page SHALL be at level 1 or more.

#### Scenario: The test names what is missing
- **WHEN** a new id has a station and a theme without a `motion` item
- **THEN** the test fails with a message that names the id and "motion at the claim"

#### Scenario: Missing art is allowed and counted
- **WHEN** a new theme's items all have the status `missing`
- **THEN** the test passes and `/progress/` counts them as missing

#### Scenario: Written before the theorem is there
- **WHEN** a theme and a station are marked `coming` and the id is not in `lean/problems.json`
- **THEN** the tests pass, no page is built for it, and the path does not show it

### Requirement: J04 The station bar
Every theorem page SHALL show a station bar with "Station n of m", the title of its chapter, a link to `/learn/`, and links to the stations before and after, all computed from `lean/journey.json`.

#### Scenario: The first and the last
- **WHEN** a station is the first or the last of the path
- **THEN** the missing neighbour is not shown as a dead link; the last station links to its landmark

### Requirement: J05 New at this station
Every theorem page SHALL show the `meets` of its station (at most three) under "New at this station" and the `can` sentence under "What you can do now". Each idea in `meets` SHALL have a popup. On every later station the popup of that idea SHALL say at which station it was met first, with a link.

#### Scenario: Four ideas
- **WHEN** a station has four entries in `meets`
- **THEN** the build stops

#### Scenario: Met twice
- **WHEN** the same idea is in `meets` of two stations
- **THEN** the build stops and names both

### Requirement: J06 No station needs an earlier one
A theorem page SHALL be complete for a reader who has seen no other page: every sign and every project word it uses has its popup there. Nothing SHALL be locked until an earlier station is visited.

#### Scenario: Arriving at station 20 from a search
- **WHEN** a reader with empty storage opens any station
- **THEN** every block is available, and every sign in its displayed Lean has a reading on that page

### Requirement: J07 The place is kept in the browser only
The reader's place SHALL be kept only in the `localStorage` key `pf` (P30) as station ids. `/learn/` and the menu SHALL then offer "Continue at station n". `/learn/` SHALL say "Your place is kept in this browser only. We never see it." and offer "Forget my place".

#### Scenario: Coming back
- **WHEN** a reader who visited stations 1 to 4 opens `/learn/`
- **THEN** stations 1 to 4 are marked with a filled dot and the word "visited", and a link "Continue" leads to station 5

#### Scenario: A station was added in between
- **WHEN** a new station was put before the reader's stored station
- **THEN** the stored id still leads to the same theorem

#### Scenario: Visited
- **WHEN** a reader opens the last step of a station or presses "Next"
- **THEN** the station's id is added to the visited list, and nothing else is recorded

### Requirement: J08 No rewards
The path SHALL show no score, streak, badge, timer, praise for an answer, or animation on completion.

#### Scenario: The last station
- **WHEN** a reader finishes the last station
- **THEN** the page says what they can do now and links to the landmark, and nothing moves or celebrates

### Requirement: J09 Landmarks
The path SHALL have four landmark pages, for Fermat's Last Theorem, the Riemann hypothesis, Navier–Stokes and P versus NP. Each SHALL have the three headings "What we proved on the way here", "What that does not show", "Where the problem stands", in this order.

#### Scenario: The state of a problem has one home
- **WHEN** a landmark for a Millennium problem is built
- **THEN** the text under "Where the problem stands" is taken from `claimed`, `accepted` and `asOf` of `lean/programme.json` without change

#### Scenario: Words that are not allowed
- **WHEN** a text of the path outside quotations of `lean/programme.json` contains "solved", "settled", "proved" or "refuted" within the same sentence as the name of a Millennium problem, without "not" directly before the word
- **THEN** the test fails and names the sentence

#### Scenario: Riemann
- **WHEN** the Riemann landmark is built
- **THEN** it contains the sentence "None of this is the Riemann hypothesis. We do not attempt an independent proof."

#### Scenario: P versus NP
- **WHEN** the P versus NP landmark is built
- **THEN** it says that the one station of the chapter is no step towards an answer, in the words of `lean/programme.json`

#### Scenario: Fermat
- **WHEN** the Fermat landmark is built
- **THEN** it says that Fermat's Last Theorem is not proved here

#### Scenario: The picture of a landmark
- **WHEN** a landmark has a picture
- **THEN** it is from the theme `millennium`, and its "must be true" says that the two friends are not at the landmark

### Requirement: J10 Side doors
`/learn/` SHALL offer the doors of `lean/journey.json` as plain links, each with one line. The link to the Millennium pages SHALL contain the words "We have proved none of them".

#### Scenario: The impatient
- **WHEN** a reader follows "Show me one whole proof now"
- **THEN** they are at `/p/example-exists-prime-ge/#proof-2`

### Requirement: J11 How Lean checks
The path SHALL have a page `/learn/how-lean-checks/` that explains statement, proof and kernel, and that contains the sentence "Lean checks the proof. It does not check that the statement says what we meant. Only a person can." It SHALL link to Human Needed.

#### Scenario: The loop is not there yet
- **WHEN** the item `kernel-loop` has the status `missing`
- **THEN** the page is complete without it and shows no placeholder

### Requirement: J12 The list of signs
The path SHALL have a page `/learn/reading-lean/` that lists every Lean sign and word taught on the path, in the order of the stations, each with its reading, one example and its first station, built from the same data as the popups.

#### Scenario: One source
- **WHEN** a reading in `lean/human/common.json` changes
- **THEN** the popup and the list show the new reading after the next build

### Requirement: J13 Base examples first
The first station SHALL be `example-exists-prime-ge`, and it SHALL be at level 1 before `/learn/` is released, with "Read it piece by piece" open and a stepped picture at the claim.

#### Scenario: The release gate of the path
- **WHEN** `/learn/` is in the built site and the first station is below level 1
- **THEN** the test fails
