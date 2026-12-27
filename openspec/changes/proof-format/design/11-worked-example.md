# 11. The worked example: `example-exists-prime-ge`

The whole station, as the reader will meet it. Files: `data/example/example-exists-prime-ge.md` (prose and examples),
`data/example/example-exists-prime-ge.json` (marks, readings, pictures), `data/example/Nat.exists_infinite_primes.lean.txt` (the Lean
from Mathlib), and the mock-up, which shows this page. All Lean below is real: the first two blocks are from
`lean/LeanBoard/Statements/ExistsPrimeGe.lean` and `lean/LeanBoard/Proofs/ExistsPrimeGe.lean`, the rest from Mathlib at the revision in `lean/graph.json`.

Theme: the stepping-stone path at the garden gate, at dusk. Stones are the whole numbers. A glowing stone is a prime.

## Top

- **Hero** (exists, present pipeline): at dusk Mācron runs along the path of stepping stones; one glowing stone is just behind, another further ahead; the path runs out of the picture.
- **Station bar:** Station 1 of 34 · First steps · All stations · Next: Fermat's right triangles.
- **New at this station:** `theorem name (inputs) : claim` · `(n : ℕ)` reads "for every" · `∃` and `∧`. "After it you can read a one-line Lean statement aloud, and say which part is the input and which the claim."

## The claim (`#statement`)

| In mathematics | In Lean, the locked statement |
|---|---|
| **[a]** For every whole number *n*, **[b]** there is a prime *p* at least *n*. | `theorem exists_prime_ge` **[a]** `(n : ℕ)` `:` **[b]** `∃ p, n ≤ p ∧ p.Prime` `:= by sorry` |
| ∀ n ∈ ℕ, ∃ p ≥ n, p prime. LaTeX source (closed): `\forall n \in \mathbb{N},\ \exists p \ge n,\ p \text{ prime}` | Read it piece by piece (open at this station): see below |

Read it piece by piece:

| Lean | Say |
|---|---|
| `theorem exists_prime_ge` | A theorem with this name. |
| `(n : ℕ)` | For every whole number n, from 0 on. |
| `:` | Now comes the claim. |
| `∃ p,` | There is a number p with … |
| `n ≤ p` | … p at least n … |
| `∧` | … and … |
| `p.Prime` | … p is prime. |
| `:= by sorry` | Here a proof must follow. This file leaves it out on purpose: it only fixes the claim. |

Easy to miss, under the Lean (from the cards of Human Needed, unchanged): `n ≤ p` allows p = n, so for n = 7 the answer p = 7 is
right; and ℕ starts at 0 in Lean.

**Stepped picture, "Pick n"** (type `line`: the whole numbers from n on, primes filled, the first one ringed). Frames, all computed:

| n | Shown | Sentence |
|---|---|---|
| 0 | 0 … 12 | The first prime at or after 0 is 2. |
| 7 | 7 … 17 | 7 is prime itself, so p = 7 works. "At least" allows equality. |
| 10 | 10 … 20 | The first prime at or after 10 is 11. |
| 20 | 20 … 31 | The first prime at or after 20 is 23. |
| 24 | 24 … 34 | The first prime at or after 24 is 29: a gap of five numbers. |

**Scene 1** (missing): close up, at the start of the path. Tlatoāni sets the white pebble on a stone that does not glow: the
challenge, n. Mācron already looks along the path. Must be true: exactly one pebble; the stone under it does not glow; a glowing stone
is visible further along.

**Loop** (missing, 6 seconds, starts only when pressed): the game of two players. Tlatoāni moves the pebble three stones on. Mācron
runs past it and stops at the next glowing stone. Then the pebble moves again. Must be true: in every round the stone where Mācron stops
glows and is at or beyond the pebble; the pebble always moves first. Sentence under it: "First the challenge, then the answer. That is ∀ followed by ∃."

Foot: "Report a problem with the claim" · "Want to check the whole statement, question by question?" → Human Needed.

## Step 1 of 2: One line from Mathlib (`#proof-1`, kind: borrowed)

**In one sentence:** Mathlib, Lean's library of mathematics, already has this theorem. Our proof hands it the number n.

**Picture:** the number line from 20 to 31, primes filled: 23, 29, 31.
**With numbers:** Take n = 20. Mathlib's theorem, given 20, says: there is a p with 20 ≤ p and p prime. That is our claim for 20, word for word. One such p is 23.

| In words | In Lean, the proof |
|---|---|
| **[a]** For every whole number n there is a prime p ≥ n. Proof: **[b]** this is a theorem of Mathlib, used for our n. | `theorem exists_prime_ge` **[a]** `(n : ℕ) : ∃ p, n ≤ p ∧ p.Prime` `:=`<br>  **[b]** `Nat.exists_infinite_primes n` |
| | ✓ Checked by the Lean kernel. The whole proof is this one line. |

Popup on `Nat.exists_infinite_primes`: "Mathlib. *Euclid's theorem on the infinitude of primes.* `theorem exists_infinite_primes (n : ℕ) : ∃ p, n ≤ p ∧ Prime p`."
Read: `:=` "The proof follows." · `Nat.exists_infinite_primes n` "Mathlib's theorem, given our n. A theorem is used like a function."
Easy to miss: the trusted statement ends in `:= by sorry`, the proof in `:=` and a real proof. Two files state the same theorem; a test
compares them letter by letter, and the kernel checks only the second.
Explanation: as today, plus: "In Lean a theorem can be used like a function. Give it a number, and it gives back a proof of the claim for that number."
Uses: `Nat.exists_infinite_primes` (Mathlib), shown in step 2. Used by: nothing else on this site.

## Step 2 of 2: Why it is true (`#proof-2`, kind: idea)

**In one sentence:** Euclid's idea, about 2,300 years old: build a number that none of 2, 3, …, n divides. Its smallest prime factor must be larger than all of them.

**Picture** (new type `factorialPlusOne`, n = 5): five boxes 1 · 2 · 3 · 4 · 5 = 120, plus one more = 121, and under it 121 = 11 · 11 with 11 ringed.
**With numbers:** Take n = 5. Then 5! + 1 = 121, and its smallest prime factor is 11. And 5 ≤ 11.

**Scene 2** (missing): Euclid's trick as a thing to hold. Mācron has tied a bundle of sticks with a cord and laid one extra stick on
top. Tlatoāni tries the small measuring rods against it one after another, and each leaves the one extra stick over. Must be true:
exactly one stick lies apart from the bundle; every rod is shorter than the bundle; no digits anywhere.

"Below are the four moves of Mathlib's own proof. Each is one line of Lean." From Mathlib, not written here: Leonardo de Moura,
Jeremy Avigad, Mario Carneiro; Apache 2.0. Sub-step links: **a** Build a number · **b** It is prime · **c** It is at least n · **d** Hand over the three things.

### 2a Build a number (`#proof-2a`)

| In words | In Lean, from Mathlib |
|---|---|
| Take **[a]** N = n! + 1, and **[b]** let p be its smallest factor above 1. | **[b]** `let p := minFac (`**[a]** `n ! + 1)` |

With numbers: n = 5: 1 · 2 · 3 · 4 · 5 + 1 = 121 = 11 · 11, so p = 11. And n = 4: 24 + 1 = 25 = 5 · 5, so p = 5.
Table, computed by the build:

| n | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|---|---|---|
| n! + 1 | 2 | 2 | 3 | 7 | 25 | 121 | 721 | 5041 |
| p | 2 | 2 | 3 | 7 | 5 | 11 | 7 | 71 |

Popups: `minFac` (Mathlib: the smallest factor above 1; of 1 it is 1), `!` (factorial; the space before `!` is needed), `let`.
Mark **a** lies inside mark **b** here. The build allows a mark inside another when it is wholly inside (nested), and refuses marks
that cross. (This widens the rule of the cards, which forbids both; the spec says so.)

### 2b It is prime (`#proof-2b`)

| In words | In Lean, from Mathlib |
|---|---|
| **[a]** N is not 1, so **[b]** its smallest factor above 1 is a prime. | **[a]** `have f1 : n ! + 1 ≠ 1` `:= ne_of_gt <| succ_lt_succ <| factorial_pos _`<br>**[b]** `have pp : Prime p := minFac_prime f1` |

With numbers: 121 is not 1, and its smallest factor above 1 is 11. If 11 had a smaller factor above 1, that would be a smaller factor of 121 too.
No picture, with the reason: the fact is about every number at once; the example with 121 says more than a drawing of one number.
Popups: `have`, `minFac_prime`, `<|`.

### 2c It is at least n (`#proof-2c`)

| In words | In Lean, from Mathlib |
|---|---|
| If p ≤ n, then **[a]** p divides n!. It also divides n! + 1, so **[b]** p divides 1. **[c]** No prime divides 1. | `have np : n ≤ p :=`<br>  `le_of_not_ge fun h =>`<br>    `have` **[a]** `h₁ : p ∣ n !` `:= dvd_factorial (minFac_pos _) h`<br>    `have` **[b]** `h₂ : p ∣ 1` `:= (Nat.dvd_add_iff_right h₁).2 (minFac_dvd _)`<br>    **[c]** `pp.not_dvd_one h₂` |

Picture (`factorialPlusOne`, n = 5, remainders): 121 shared into twos, threes, fours, fives, one left over each time.
With numbers: n = 5: 121 = 2 · 60 + 1 = 3 · 40 + 1 = 4 · 30 + 1 = 5 · 24 + 1.
Easy to miss: `∣` is "divides", typed `\|` in Lean. It is not the bar `|` of absolute values. (New common trap `divides-bar`.)
Explanation: a proof by contradiction. `fun h =>` says: suppose `h`, that n ≥ p. Then `h₁` and `h₂` follow, and the last line says that this cannot be.

### 2d Hand over the three things (`#proof-2d`)

| In words | In Lean, from Mathlib |
|---|---|
| So **[a]** p is a number with n ≤ p and p prime. | **[a]** `⟨p, np, pp⟩` |

With numbers: for n = 5 the three things are 11, a proof of 5 ≤ 11, and a proof that 11 is prime.
Explanation: this is how every proof of a statement with `∃` ends: by showing the thing.

After the sub-steps: Easy to miss, for the whole step: Euclid's prime is some prime at least n, not always the first one. For n = 5
it is 11, although 5 and 7 are primes too. Fold: "The whole proof in Mathlib, 10 lines" (closed).

## End of the station

"What you can do now: read a one-line Lean statement aloud, and say which part is the input and which the claim."
Next: Fermat's right triangles · Stop here, your place is kept · All stations.

## What this example asks of the implementer

A new picture type `factorialPlusOne`; sign popups for `∃ ∧ ≤ : := ∣ ! ⟨ ⟩ let have fun`; the common trap `divides-bar`; nested marks;
the Mathlib snapshot and its test; two scenes and one loop to be made in the art phases; and the old address
`#proof-2` now shows more than before, but the same step.
