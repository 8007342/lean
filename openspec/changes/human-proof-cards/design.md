# Design: Human Proof cards

## 1. A card

```
| < All statements                                   |
| 1 The claim   2 Compare   (3 Check)                |
| Erdős 889: two new primes                          |
| Check 2 of 7 · a definition          [==>-------]  |
|                                                    |
| Does this …                                        |
| | IN MATHEMATICS                                 | |
| | v(n,k): how many primes divide n + k and none  | |
| | of [n, n+1, …, n+k−1]                          | |
| … mean this?                                       |
| | IN LEAN                                        | |
| | ((n + k).primeFactors.filter (fun p =>         | |
| |   ∀ i ∈ [range k], ¬ p ∣ n + i)).card          | |
| The marked part: `range k` is 0, 1, …, k − 1.      |
| [picture: n=5, k=3: 5 6 7 | 8, primes struck out]  |
| (!) Easy to miss: `range k` stops BEFORE k.        |
| [+] All of `v`, the definition, word for word      |
| [+] What do the signs mean?   (only those above)   |
|                                                    |
|  [ Yes, the same ]  [ No ]  [ Not sure ]           |
| Back                 Stop here and send what I have|
```

- **One question, one page.** `/human-needed/<id>/answer/` is card 1, `/answer/2/` card 2, …, `/send/` the end. So the browser's Back works,
  a card can be linked, and it reads without JavaScript.
- **Everything on the card.** No "see above", no link needed to answer. A definition used by the marked Lean stands on the card in full, and so do the
  definitions it uses, closed below it. If the reader has met it on an earlier card, it is still there.
- **The same mark on both sides.** The piece in question is highlighted in the mathematics and in the Lean, with the same colour and the same
  small letter (a, b), never by colour alone. The Lean keeps its syntax colours.
- **From small to whole:** definitions first (each after those it uses), then the pieces of the statement, then the whole claim, then
  what only a person can know (is this the theorem from the source?).

## 2. Moving on

The operator's words: only accepting that the piece looks correct moves to the next question. We take it this way:

- Nothing is chosen in advance and there is no "Next" without an answer. An answer opens the next card.
- **"No" and "Not sure" also go on,** after one optional line, "What looks wrong?" / "What is unclear?". Reason: a "no" is the most useful answer we can
  get. If only "yes" opened the way, tired readers would press "yes", and the check would be worth nothing.
- The three buttons look alike. No praise for "yes", no colour for right and wrong.
- "Stop here and send what I have" is on every card: a part is useful. The end page lists each answer with a link back to its card.
- Answers stay in the tab (sessionStorage, as now). Without JavaScript the cards are plain pages, and the end page shows the text to fill in.

## 3. Easy to miss

Two levels, each with a sign and a word, not only a colour:

- **Yellow, "Easy to miss":** the Lean is right, but reads differently from what one expects. `range k` stops before `k`; `¬ p ∣ n + i`; `ℕ∞` has infinity.
- **Red, "This changes the meaning":** at some value Lean's answer differs from the usual one, and that value is not excluded here. Division
  by zero is 0; `5 - 7 = 0` for natural numbers; the sum of a series that does not converge is 0; the derivative of a function without one is 0; the supremum of an unbounded set of reals is 0.
  A red one must say what happens **in this statement**, and whether it matters. If it cannot matter here, it is yellow, with the reason.

A warning belongs to a card and names the words it is about. The common ones live once in `lean/human/common.json`, with a tiny example that Lean itself
evaluates in a test, so that a warning about Lean cannot be wrong unnoticed. The card adds one sentence: why it matters here.

## 4. Pictures

Each card may name one picture from a small set drawn by the build as inline SVG, with the numbers given in the data: a row of numbers with a
stretch marked (`range`), divisors crossed out (`divides`), a supremum as a growing bar (`sup`), a function and its bound (`bound`), a sum of
terms (`series`), a grid (`grid`), an implication as two regions (`implies`). The card's own numbers are computed by the build, never typed. Text
alternative required. No picture is better than one that shows something else.

## 5. Data: `lean/human/<id>.json`

```json
{ "id": "erdos-889-v0-gt-1",
  "cards": [
    { "kind": "definition",
      "of": "v",
      "math": "$v(n,k)$: how many primes divide $n+k$ and none of [[a|$n, n+1, \\dots, n+k-1$]]",
      "lean": { "from": "v", "mark": { "a": "range k" } },
      "ask": "Are the numbers that must not be divisible the same on both sides?",
      "explain": "`range k` is $0, 1, \\dots, k-1$, so `n + i` runs from $n$ to $n+k-1$.",
      "picture": { "type": "range", "n": 5, "k": 3 },
      "miss": [{ "common": "range-stops-before", "here": "So $n+k$ itself is not in the list, as it must be." }] } ] }
```

- `kind`: `definition`, `piece`, `whole` or `source`.
- The Lean is never copied into the data. `from` names a definition or `statement`; the build takes the text from the Lean files, and `mark` must occur
  there, or the build stops. The definitions shown are found by the build.
- `math`, `ask`, `explain`: sentences of at most 25 words. An unknown word is explained on the card where it stands.
- **Coverage, checked by the build:** every line of the statement and every body of a pinned definition is on some card. Nobody can skip a hypothesis.
- A theorem without a file keeps today's step 3.

## 6. What is sent

The same GitHub form as now: the commit, the hashes, one line for each card (`3 yes`, `4 no: …`). The address has a limit of 6,000 characters; the build tests the
longest case, and the text to copy is always complete. An answer counts for these exact hashes only.

## 7. Later

The same cards for a definition or lemma inside a proof, for drafts that are still in doubt, and for the steps of a CentiLEAN outline. Several
readers sharing the cards of one long statement. Not in this change.
