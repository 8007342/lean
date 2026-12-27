# How to write a card

For everybody who writes `lean/human/<id>.json`. Learned from the first five files (`work/4065-hcrd`, 2026-12-26). The format is in `design.md` section 5.

1. **Never argue for "yes".** We ask because we may be wrong. A card says what the Lean means and stops. The person decides if that is the
   mathematics. Not: "so both sides match", "as intended", "correctly", "matches the usual definition", "Why it holds: …". Instead: "`Real.log` is the logarithm with base e."
2. **Ask about one thing that could be wrong,** in words that a wrong Lean would fail. Weak: "Does this inequality bound the difference by C?"
   Strong: "Is log x subtracted once, after the sum, and not from every term?" Never "Is it clear that …": that asks about our words, and the build refuses it.
3. **Use the exact word.** "At least n" is not "above n". The question must not be looser than the Lean.
4. **Write for the level of the statement** (`level` in `lean/review-guide.json`). School: no "quantified", "implicit", "coerces", "truncates", "hypothesis",
   "type". Say "for every", "Lean fills these in", "is read as", "is cut off at 0", "condition", "kind of number". Any level: explain each sign of the marked
   Lean on the card, also `𝓝`, `atTop`, `⌊x⌋₊`.
5. **At most two warnings on a card,** and only traps a reader could fall into here. If the trap cannot matter, leave it out, unless a careful reader would
   worry about it; then say in one sentence why it is excluded: "x is at least 1, so log 0 never occurs."
6. **Red is for a changed meaning** at a value that is not excluded. If a statement has none, it has none. Do not invent one.
7. **Prefer a small example with numbers** to a general sentence: "For n = 10 the first such prime is 11."
8. **The card for the source** asks what only a person can know, says what we know and from where, and names what the source has and we do not.
9. **No words of the project:** no "smoke test", "board entry", "toolchain", "pinned".
10. Sentences up to 25 words. Read it aloud as somebody who has never seen Lean.
11. **The example in `examples.json`** says what to take, in the words of the card, and one thing that can be seen in it. It never says that the statement is right.
