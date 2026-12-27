## ADDED Requirements

### Requirement: Human Proof cards
For each statement with a checked proof, step 3 of Human Needed SHALL be a walk through the cards of `lean/human/<id>.json`, one page each, from the
definitions through the pieces of the statement to the whole claim. Each card SHALL ask one question and hold everything needed to answer it.

#### Scenario: A reader has forgotten the page before
- **WHEN** a reader opens any card directly
- **THEN** the mathematics, the Lean, the full text of every project definition it uses and the meaning of its signs are on that page

#### Scenario: Nothing is left out
- **WHEN** a line of the statement or a body of a pinned definition is on no card
- **THEN** the build stops and names it

#### Scenario: A statement without cards
- **WHEN** a statement with a checked proof has no file `lean/human/<id>.json`
- **THEN** the build stops and names the file

#### Scenario: A card without a picture
- **WHEN** a card other than the one for the source has neither a picture nor a reason in `noPicture`
- **THEN** the build stops and names the card

#### Scenario: The Lean text changes
- **WHEN** a marked piece no longer occurs in the Lean source
- **THEN** the build stops and names the card

### Requirement: Every answer moves on
A card SHALL offer yes, no and not sure with equal weight and none chosen in advance. Any of the three SHALL open the next card.

#### Scenario: The reader says no
- **WHEN** a reader answers "no"
- **THEN** they may write one line about what looks wrong, and go on or send what they have

### Requirement: The same definition is asked once
Where two statements ask the same card about a definition, an answer to one SHALL be offered on the other, and kept only when the reader
says so. "The same" means the same Lean, marks, mathematics, words, warnings and question. The offer SHALL come from the open tab only.

#### Scenario: A definition answered before
- **WHEN** a reader answered a card in one statement and opens the same card in another
- **THEN** the page says where and how they answered, with one button to keep the answer and one to look again, and nothing is filled in yet

#### Scenario: An answer is kept
- **WHEN** the reader keeps that answer
- **THEN** the next card opens, and the end page, the link and the text all name the statement that the answer comes from

#### Scenario: The reader has sent the answers
- **WHEN** the thanks page opens
- **THEN** the answers of every statement are gone, those about shared definitions stay in the tab to be offered, and a button forgets them too

#### Scenario: One definition, two cards
- **WHEN** two statements have different cards for the same marks in the same definition
- **THEN** a test fails and names both

### Requirement: The length is said at the start
The first page of a statement with more than ten questions SHALL say how many there are, how many are about definitions, and that a reader may
stop after any of them. The landing page SHALL recommend one short statement as the first, with a reason.

#### Scenario: A long statement
- **WHEN** a reader opens the first page of a statement with 21 questions
- **THEN** one line says so before they begin

### Requirement: The marked lines are in sight
A long Lean text on a card SHALL show its first line and the lines around the marks, say how many lines are left out, and hold the whole text
behind "Show all". On the card for the source the definitions SHALL be closed.

#### Scenario: A mark near the end of a long definition
- **WHEN** a marked line stands below many unmarked ones
- **THEN** the marked line is shown without opening anything, and the whole text is one press away

### Requirement: Cards by keyboard and by ear
After an answer the focus SHALL be on the heading of the next page, which is read with the number of the question. The letters of the marks
SHALL be read as marks, with their beginning and end. Text in pictures SHALL have a contrast of 4.5, and lines that carry meaning 3, light and dark.

#### Scenario: An answer by keyboard
- **WHEN** a reader presses an answer with the keyboard
- **THEN** the next page opens with the focus on its heading, and a screen reader says the heading and "Question 5 of 13"

### Requirement: Is there anything like this
The card for the whole claim SHALL say, before its question, whether anything meets the conditions of the theorem, with the example and a link to its
Lean test. Where only trivial examples are possible, or no test is needed, it SHALL say that and why. The theorem page SHALL show the same words, and
SHALL say that an AI and Lean checked this, not a person, and that it does not show that the statement means what its title says.

#### Scenario: Only constants are possible
- **WHEN** a reader opens the card for the whole claim of Liouville's theorem
- **THEN** it says that only constant functions meet all conditions, and that this is what the theorem itself says

#### Scenario: A test is renamed or a statement is new
- **WHEN** a test named in `lean/human/examples.json` is not in its Lean file, or a statement has no entry there
- **THEN** the build stops and says which

### Requirement: Warnings where they matter
A card SHALL show the traps of Lean that concern its piece, as "Easy to miss" or, where a value that is not excluded gets an unusual result,
as "This changes the meaning". The level SHALL be told by a word, not by colour alone.

#### Scenario: A warning about Lean
- **WHEN** a common warning is written in `lean/human/common.json`
- **THEN** its example is evaluated by Lean in a test
