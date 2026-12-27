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

### Requirement: Warnings where they matter
A card SHALL show the traps of Lean that concern its piece, as "Easy to miss" or, where a value that is not excluded gets an unusual result,
as "This changes the meaning". The level SHALL be told by a word, not by colour alone.

#### Scenario: A warning about Lean
- **WHEN** a common warning is written in `lean/human/common.json`
- **THEN** its example is evaluated by Lean in a test
