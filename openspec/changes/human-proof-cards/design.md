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

- **The order was changed in the pilot:** the closed folds come before the warnings, so that the warnings stand right above the question. The question has
  its own line there, because "does this mean this" is too wide to answer. `The whole claim in words` is a fold on every card but the last two.
- **One question, one page.** `/human-needed/<id>/answer/` is card 1, `/answer/2/` card 2, …, `/human-needed/<id>/send/` the end. So the browser's Back works,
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
- **"No" and "Not sure" also go on.** The optional line "Is something wrong or unclear?" stands above the buttons for all three. The first plan asked for it after
  "no"; then "no" would have cost two presses and "yes" one. Reason: a "no" is the most useful answer we can
  get. If only "yes" opened the way, tired readers would press "yes", and the check would be worth nothing.
- The three buttons look alike. No praise for "yes", no colour for right and wrong.
- "Stop here and send what I have" is on every card: a part is useful. The end page lists each answer with a link back to its card.
- Answers stay in the tab (sessionStorage, as now). Without JavaScript the cards are plain pages with a link
  "Next question", and the end page shows the text to fill in. The same happens if the browser refuses to keep anything.
- Each card is a page of its own, so the browser itself starts at the top. After an answer the script puts the focus on the heading, without
  scrolling. The heading is described by the line above it, so a screen reader says the title and "Question 4 of 13". It stays where it is on any other visit.
- **The same definition is asked once.** The build gives a card about a definition a fingerprint of all that the reader sees: Lean, marks, mathematics, words, picture,
  warnings, question, and the definitions it uses. If two statements have the same fingerprint, an answer to one is offered on the other. It is never filled in
  by itself, because a reader who did not press did not answer. The page, the link and the text say "kept from ...". These answers stand apart from the others in
  the tab (`human-needed-same`), else the thanks page would clear them just before they are useful. That page has a button that forgets them.
  A warning's "here" must then be true in every statement with that definition: `scripts/human-cards.test.mjs` compares the cards.
- More than ten questions are announced on the first page, with the number about definitions.
- `site/human.js` had a limit of 4 KB and was at 4.0. Keeping answers from page to page, listing them and putting the lines into what is sent took 1.6 KB more.
  The limit is now 6 KB. One file is still better than two: both use the same store, link and text.
- **The old form is gone.** Since every statement has cards, the page with all questions at once was removed, with its part of `site/human.js` and the list
  `questions` in `lean/review-guide.json`. A new statement needs its cards before the site builds.

## 3. Easy to miss

Two levels, each with a sign and a word, not only a colour:

- **Yellow, "Easy to miss":** the Lean is right, but reads differently from what one expects. `range k` stops before `k`; `¬ p ∣ n + i`; `ℕ∞` has infinity.
- **Red, "This changes the meaning":** at some value Lean's answer differs from the usual one, and that value is not excluded here. Division
  by zero is 0; `5 - 7 = 0` for natural numbers; the sum of a series that does not converge is 0; the derivative of a function without one is 0; the supremum of an unbounded set of reals is 0.
  The pilot has no red one: Lean's `v(0,0)` is unusual, but the theorem leaves out $n = 0$.
  A red one must say what happens **in this statement**, and whether it matters. If it cannot matter here, it is yellow, with the reason.

A warning belongs to a card and names the words it is about. The common ones live once in `lean/human/common.json`, with a tiny example that Lean itself
evaluates in a test, so that a warning about Lean cannot be wrong unnoticed. The card adds one sentence: why it matters here.

### Is there anything like this?

A theorem "if A, then B" says nothing when nothing satisfies A. Lean's kernel does not notice that, and a reader cannot see it easily. For every
statement `research/lean/vacuity.md` has the answer, found by an AI, with small tests in Lean. Readers see it in two places, from one file
`lean/human/examples.json` (section 5):

- **On the card of the whole claim**, after the picture and the closed folds and before the warnings: the question "Is there anything like this?", the
  example, and a link to the test. The warnings stay right above the question.
- **On the theorem page**, in "How far to trust it", between what Lean checked and what a person checked: the same words. The page says that this is a
  check by AI and Lean and not by a person, and that it does not show that the statement means what its title says.

| `kind` | When | The words |
|---|---|---|
| `tested` | Lean has checked an example | "Yes: take …" |
| `trivial` | Only a trivial example is possible | "Only …", and why. Today one statement: only constants meet all conditions of `liouville-space` |
| `none` | No condition that could be empty | Why no test is needed, in a sentence. There is no link |
| `known` | The literature has an example, and our Lean does not | "Yes, but Lean does not check it here.", and whose theorem it is. There is no link. Today one statement: that there is an NP-complete problem is the Cook–Levin theorem |

The note is plain: no green, no tick, no sign of a warning. It must not argue for "yes" (`writing.md`, rule 1), so it ends with what it does not show.
A picture stands in it only where a type of section 4 draws **this** example. The fading shear flow and the vortex have none: the flows that we draw are other ones.

## 4. Pictures

Each card may name one picture from a small set drawn by the build as inline SVG (`scripts/human-pictures.mjs`, with the types in `scripts/pictures/`), with a few starting numbers in the data. Every other
number is computed by the build or read from the Lean on the card. The build writes the caption and the text alternative. No picture is better than one that shows something else.

| `type` | Needs | Shows |
|---|---|---|
| `factors` | `n`, `k` | The prime factors of n + k, a repeated one marked "again" |
| `range` | `n`, `k` | n, …, n + k − 1 for `range k`, and n + k outside. For `Ioc` and `Icc` take `interval` |
| `interval` | `set`, `from`, and `to` or `x`; may have `only` | A number line for `Finset.Ioc` or `Finset.Icc` in ℕ: which numbers are in, and if each end is. See below |
| `divides` | `n`, `k` | For each prime of n + k, which earlier numbers it divides, and if it is kept |
| `sup` | `f`, `name`, `n`, `to` | Bars f(n, k) for k = 0 … `to`, with a line at the largest |
| `outside` | `to` | The numbers 0 … `to`, those in the set `{…}` of the Lean struck out |
| `bound` | `f`, `name`, `from`, `to` | Bars above the bound `1 < …` of the Lean, for each n that is not left out |
| `implies` | `if`, `then`, `not` | Two boxes: what is claimed, and the case where nothing is claimed |
| `line` | `set` (`ℕ`, `ℤ`, `ℝ`); `to` for whole numbers, with optional `without`, `atLeast`, `only: "prime"`; `above` or `atLeast` for `ℝ`; nothing more for `ℝ≥0∞` | Which numbers a letter may stand for. What is left out is an empty dot |
| `series` | `f`, `x`, optional `minus: true` | One x: the term of each prime as a bar, or the factors of a product. With `minus`: the whole sum above what is taken away once |
| `points` | `f`, `at` (3 to 9 numbers), `C` if the claim has such a constant | A few x: a dot for the value, and the room or the limit that the theorem gives it |
| `grid` | `to` (2 to 4) | x⁴ − y⁴ for small x and y |
| `triangulation` | `show`: `corners`, `complex`, `fill`, `colours`, `rule`, `full`, `count`; `side`, or `colours` as one text of digits for each row from the top | A triangle cut into small ones. Colours that break Sperner's rule are refused |
| `shadows` | `sides` (three), `show`: `pairs`, `left`, `right`, `both` | A box and its three shadows, the volume squared and the product of the areas |
| `length` | `coords` (three) | A vector as the diagonal of a box, with its length |
| `cube` | | The box of side 1 in space, with a neighbour. Which faces, edges and corners belong to it is computed from the interval in the Lean: `Ico`, `Icc`, `Ioc` or `Ioo` |
| `brackets` | `C` | One example field, and three places for the third power with their values. All three look alike: the reader finds the one in the Lean |
| `stretch` | `matrix` (2 × 2) | The circle of vectors of length 1 and its image, with the longest vector |
| `zeros` | `T`, `show`: `zeta`, `right`, `window`, `finite`, `count` | The critical strip near height T with the zeros of ζ, which the build computes |
| `curve` | `show`: `before`, `root`, `limit`, `one`, `two` | A function up to a, its limit there, √(−x) which is excluded, and smooth functions that continue it |
| `saddle` | `at` (two) | How x₁² − x₂² bends in the two directions, and that the sum is 0 |
| `oneforall` | `letter`, `over`, `examples` (three) | "There is C, for every u" beside the other order |
| `smooth` | `without` (primes not in P), `show`: `numbers`, `list`, `lcm` (with `n`), `sum`, `extra` | The numbers built from the primes of P, their list, its least common multiples, and the sum |
| `subsets` | `n`, `k`, and `sets` or `pairs` or neither | Which sets are vertices of J(n, k), which two are joined, or what the two numbers in the name are |
| `colours` | `k` (2 or 3) | J(2k, k) with the fewest colours, found by trying all |
| `beyond` | `is`, `to` | Which values pass `> k + 1` or `< 3 * n` at the end of a statement |
| `plane` | `show`: `pairs`, `unit`, `apart`, `allowed` (with `n`), `most`, `below`; `sets` (names in `SHAPES`) | Small sets of points: full lines at distance 1, dashed ones longer, thick ones shorter |
| `ruler` | `to` | The distance from (0, 0), by Pythagoras |
| `character` | `show`: `values`, `stretch`, `sum`, `product` (with `q`, `order` 2 or 4), or `sizes` (with `at`) | A character modulo a prime, its sums over a stretch, and the bound for C = 1 |
| `remainders` | `show`: `primes`, `add`, `nonzero`, `equation`, and its numbers | Remainders modulo p, and which primes have a solution of xⁿ + yⁿ = zⁿ |
| `region` | `show`: `widths` (with `at`), `height`, `edge`; optional `c` | The region without zeros, to scale. The power of the logarithm and the least height come from the Lean |
| `flow` | `f`: `rest`, `constant`, `spread`, `speedup`, `turn`, `squeeze`, `steep`, `zoom` or `five` | Arrows in one to five boxes. The divergence and the vorticity are computed from the arrows. `steep`: a fast uniform wind and a slow shear at one scale, each with its speed and the size of its derivative, computed from the field that is drawn |
| `tiles` | `show`: `value`, `start`, `solution`, `flow` or `spin` | A pattern with period 1 on six tiles: the arrows, the pressure, or ω² with the one tile that is added up. For a set of times the caption names it: a time in `J`, or from 0 to `T` with or without the end |
| `step` | | The derivative of v along u: v at a point, and a step further |
| `terms` | `show`: `left`, `right`, `force` or `scale` | The equation as boxes with their signs. `scale`: the power of ℓ that each box gets, computed from the powers in the Lean |
| `matrix` | `a`: 2 or 3 rows of whole numbers | The derivatives of a linear v, the diagonal marked, and its sum |
| `timeaxis` | `rows`: one to three pairs [words, Lean], or `sets: true`, or `zoom: 2` | At which times something is asked. The ends are read from the Lean: `≥ 0`, `> 0`, `v x 0 =`, `Icc 0 T`, `Ico 0 T`, and `T'` where the Lean says `T' > T`. For `∈ J` and `×ˢ J` an example is drawn, and the caption says so. `sets`: three examples of a set of times `J`. `zoom`: time t of the new flow and ℓ²t of the old one |
| `questions` | `strings`: one to five strings of bits | Each string with its answer to “is the first bit 1?” |
| `stacks` | `input`: two to five bits | The stacks of a machine for that question, at the start and at the end |
| `growth` | `sizes`: two to four whole numbers up to 45 | n² and 2ⁿ for these n |
| `pairing` | `x`, `w`: strings of bits | The two strings as one input, in two colours, with the sum of the lengths |
| `sudoku` | `puzzle`, `filled`: four groups of four digits, 0 is empty | A question and a certificate. It refuses a grid that is not a solution |
| `divisors` | `yes`, `no`: numbers from 4 to 16 | Every w between 1 and x, and which ones divide x. It refuses a “no” that has a divisor |
| `limit` | `x`: one to five bits, `lengths`: up to four | For p(n) = 2n, which lengths of w are allowed and which are too long |
| `serve` | `strings`: three strings of bits | Three inputs with a line to the same p and R |
| `inside` | | P in a box inside NP, with a question mark in the rest of NP |
| `paddle` | `axes`: two of 1, 2, 3 | Two wheels that turn about these axes, each with its curl, computed from the flow by the formula of the Lean |
| `roof` | | For an exact flow: the size of the curl at four places and five times, under a curve b(t) |
| `totals` | | 1/√(1 − t) and 1/(1 − t): the total under the first stays finite, under the second not |
| `corkscrew` | | A flow that turns with the height, and its mirror image. The total of velocity times curl over the box is computed from the flow: 2π and −2π |
| `links` | | Two rings that are linked and two that are not, with the linking number from the integral of Gauss. The caption says that this is a picture of the idea, not of a flow in the theorem |
| `layers` | `show`: `square` or `largest` | Sliding layers without friction, with friction, and their difference, with the total of its squares or the largest one |
| `apart` | `show`: `square` or `largest` | How far the two flows are apart over time, for three viscosities, and one C for all of them in a table |
| `rate` | `show`: `square` or `largest` | The same distance for nine viscosities, under C · ν² or C · √ν: with a C that is large enough, and with one that is too small |
| `lift` | | A point and three steps h from it, in the direction that the Lean names |
| `heights` | `show`: `start` or `later` | The arrows of an exact flow at eight places and three heights. It refuses a flow that changes after the step in the Lean |
| `rewrite` | `input`: two to five bits | The stacks before and after, for the rule that leaves out every 0 |
| `reduce` | `show`: `rule`, `right` or `wrong` | That rule on six short strings; the answers of A and B side by side; two rules that the definition refuses |
| `ways` | | Which problem must be in P, and about which one the theorem speaks. The letters are read from the Lean |
| `boxes` | | The box of side 1 for n = 1, 2 and 3, with the sides that belong to it |
| `wind` | `show`: `start` or `later` | Sliding layers with a wind: the start, its mean and the difference; or the flow at a later time minus that mean, and the square of it, with the total |
| `fades` | | The factor of the Lean over time for three viscosities, one of them 0, and a table with its root |
| `stripes` | | Wide stripes, whose total is on the bound at every time, and finer stripes, which fade faster. It refuses a factor in the Lean that is too small, or that is not reached |
| `windy` | | The same layers without wind and with it, and the integral of the squared speed for both |
| `cubed` | | The time E / (2ν³), with the numbers read from the Lean, as a curve and a table for four viscosities |
| `early` | | For two viscosities, a line of time: the part where trouble is not excluded, and the part where it cannot begin |
| `carry` | | A certificate for f(x) serves for x: a string with a divisor as certificate, and one for which every certificate is refused |
| `beside` | | Sliding layers: the exact flow, a rough copy and the difference, and the strength of both over time |
| `missed` | | The four terms of the residual at one place: they cancel for the exact flow, and not for the rough copy |
| `sized` | | Two differences of the same height with their `size`, split into values and slopes |
| `roofs` | `show`: `steep` or `bent` | The first or the second derivative in the Lean example at three times, under G or under H |
| `gaps` | | A wave whose slope is 0 at every point of a grid, and large between them |
| `leftover` | | The total of the squared residual in the Lean example, under R |
| `swells` | | The factor of the Lean over time, for waves of three strengths |
| `room` | | The left side of the inequality for two strengths beside the allowed number: one passes, one gets no answer |
| `until` | | The times that the approximate flow guards, and the times after E / (2ν³), which overlap |
| `spots` | | A flow in one box, and the spin at three places as one number each |
| `ranges` | | The smallest and the greatest spin at the times s and t, between the bounds m and M |
| `cools` | | The spin along a diagonal at three times: friction lowers the top and lifts the bottom |
| `carried` | | Without friction a wind carries the spin along: at one place it goes from the lowest value to the highest |
| `pulled` | | The greatest spin over time, of a flow in the plane and of the flow in space from the Lean test |
| `strips` | `show`: `given` or `both` | Strips of film: five pictures of a flow that changes in time, and the same film run backwards |
| `turns` | `show`: `any` or `last` | One picture of a flow and the same with all arrows turned: high and low pressure stay |
| `same` | | The terms of the equation without friction at one place, forwards and backwards |
| `stirs` | | With friction: the strength of a flow, of its film run backwards, and of a real flow from the same start |
| `bars` | | The stirring of sliding layers with friction at five times: it shrinks |
| `fading` | | Strips of film with friction: the arrows get shorter, and backwards they get longer |
| `steady` | | Strips of film of a steady wind, forwards and backwards |
| `squeeze` | | The stirring at the start, at the end, and at the start again, by the factor of `comes_to_rest` twice |
| `pair` | | Two flows of the Lean test that start near each other, at two times |
| `slopes` | | The steepness of one of these flows, under G |
| `average` | | Two differences with the same integral of the square: one low and wide, one high and narrow |
| `grows` | | The real distance of the two flows over time, below the bound of the theorem |
| `later` | | Three changes at the start: the smaller one becomes large later |
| `thinner` | | The flow of the Lean proof from above at four times: the stripes that move up get thinner |
| `between` | | The greatest spin of this flow between the two lines of the theorem |
| `growths` | | This growth beside a made-up curve that becomes infinite at the time 1, marked as a sketch |
| `speeds` | | The greatest speed of this flow, which stays the same, and its greatest spin, which grows |
| `reflect` | | A point and three arrows with their mirror pictures, by the rule in the definition |
| `onedirection` | | One flow with a mirror in each of its two directions: it runs along one and through the other |
| `ownpicture` | | A start that is its own mirror picture, with one pair of places marked |
| `staysso` | | Whirls that a wind carries along the mirror, at two times |
| `twoplanes` | | Why there is a wall at 1/2: the places 1/2 and −1/2 are mirror pictures and one period apart |
| `slides` | | Whirls between the two walls, with arrows that slide along them |
| `besides` | | These whirls beside a flow whose start is not its own mirror picture, and which streams across |
| `coordinates` | | Two points on squared paper and their distance, from the squares |
| `wholepoints` | | The points (n, 0) on a line, which go on without end |
| `everypair` | | A triangle, and the table of all nine distances of p and q |
| `wholeornot` | | A triangle that passes, and a square with side 1 that fails |
| `throughtwo` | | The line through a and b, with some values of t |
| `onlysome` | | A set S inside one line, with empty places between its points |
| `eightpoints` | | Eight points on a circle with whole-number distances, in exact numbers |
| `anchors` | | Three fixed points, a further point, and the two differences of its distances |
| `sizes` | | Blocks of trees with 1, 2, 3 and 4 trees along each side |
| `orchard` | | An orchard from above: trees that can be seen, hidden trees, and some lines of sight |
| `places` | | The nine trees of a square with k = 3, with their i and j |
| `nearer` | | One tree, and the box of all trees that are nearer in both directions |
| `crossways` | | The same tree with one tree on the line and one beside it, and the two products for each |
| `foursights` | | The hidden square at (14, 20) and the four trees in front of it |
| `nine` | | The nearest hidden square for k = 3 with a common divisor for each tree, found by computer |
| `truth` | `show`: `or` or `and` | The four cases of yes and no, and the answer of A or B, or of A and B |
| `testpair` | `show`: `apart` or `joined` | The two test problems of the Lean on four strings, alone or with “or” and “and” |
| `manyone` | nothing | Three problems of NP, each with its own rule into the one problem B |
| `halves` | nothing | The four cases of "in NP" and "NP-hard", and in which of them a problem is NP-complete |
| `never` | nothing | Three rules on one string: from "always yes" to "always no" the answer is never the same |
| `relay` | nothing | A question of A, answered with a fast machine for B |
| `twocases` | nothing | P = NP with B inside, or P inside NP with B outside of P. Nobody knows which one is right |
| `sameset` | nothing | What is in NP has an arrow to B, and what is not in NP has none |
| `handon` | nothing | From A to B and on to C: two rules in a row |
| `satnames` | nothing | The three variables of the example and their names in bits |
| `satliteral` | nothing | "y" and "not y": the same name, another sign |
| `satformula` | `show`: `clause` or `formula` | One clause as an "or", or both clauses joined by "and" |
| `satcases` | nothing | The four cases of a value and a sign, and when the literal is true |
| `satchoice` | nothing | The formula under two choices: one leaves a clause without a true literal |
| `satall` | nothing | All eight choices for three variables, and those that make the formula true |
| `satsigns` | `show`: `signs` or `bits` | The four signs, alone or with their two bits |
| `satcode` | `show`: `literal`, `clause`, `formula` or `bits` | How a part of the example is written |
| `satanswers` | nothing | Five strings and the answer of SAT, with the empty string and the empty clause |
| `satcert` | nothing | Three certificates, the variables that they list, and which one is accepted |
| `sathalves` | nothing | The easy half of Cook and Levin, claimed here, and the hard half, not claimed |
| `fork` | | Two certificates for “A or B”: the first bit says to whose checker the rest goes |
| `toolong` | | A certificate that is too long, without the cut and with it |
| `twokeys` | | One certificate for “A and B” that holds two, with a mark before each bit |
| `tofro` | | Six equal steps to and fro between two points: why the corners must be different |
| `oncircle` | | A square on a circle, and a rhombus that is on none |
| `unequal` | | A rectangle on a circle: why the sides must be equal |
| `closing` | | Five corners, with the side from the last one back to the first |
| `fivestar` | | The star with five points, which meets the definition |
| `manysides` | | Regular polygons with 3, 4, 5 and 6 corners |
| `almost` | | A triangle with equal sides on graph paper, whose top corner misses the crossings |
| `tilted` | | A tilted square with all corners on crossings |
| `spacetriangle` | | A triangle with equal sides and whole-number corners in space |
| `spelled` | | The sum of a small polynomial, line by line, for one place |
| `constanttwo` | | The constant 2, a prime at every place: why the polynomial must not be constant |
| `odds` | | The values of 2 n + 1, a place N, and a value behind it that is no prime |
| `echo` | | The values of n² + n + 41 in steps of 41², each a product with 41 |
| `forty` | | Euler's forty primes in a row, and then 41 · 41 |
| `thirty` | | The numbers 1 to 30 without those that share a factor with 30: only primes are left |
| `sixty` | | The same for 60, where 49 is left and is no prime |
| `tenkind` | | The ten numbers with the property of 30, found by computer up to 1000 |
| `fromzero` | | The first four primes with Lean's numbers 0 to 3, their product, and the square of the next |
| `race` | | The product of the first n primes and the square of the next, for n = 1 to 5 |
| `twobars` | | A flat and an upright bar on a board, with rows and columns counted from 0 |
| `kept` | `show`: `out` or `once` | What the conditions of a tiling keep out: a bar that sticks out, or a gap and an overlap |
| `mixture` | | A board with 3 rows and 2 columns, covered by one flat and two upright bars |
| `tones` | | The 6 by 6 board in 4 slanting colours, how often each occurs, and one bar |
| `cutoff` | | A larger board after cutting off strips, with the colours in the corner that is left |
| `fourways` | | A peg with four neighbours, and the four squares where it could land |
| `nojump` | | A jump that is allowed, one over an empty square, and one onto a peg |
| `onejump` | | Three squares before and after a jump |
| `army` | | The 20 pegs of `Moves.lean`, with the numbers of the rows and the line |
| `game` | `show`: `twenty` or `row_two` | A game read from `Moves.lean` and played move by move. A strip of boards that the reader moves sideways, without a script; on paper it wraps |
| `weighing` | | The weights 1, g, g², … around a square on row 5, and a jump that costs nothing |
| `onemove` | | A pile before and after one move, with the limit for this move and for the next one |
| `gametree` | | All games from 4 coins as a tree. Each box says if the player to move can force a win |
| `firsttakes` | | The first moves from 4 coins, and to take all 4, which is not allowed |
| `placelist` | | The list of the Fibonacci numbers with their places, and the split of 12 |
| `whowins` | | The piles with 2 to 13 coins, who can force a win, and the Fibonacci numbers |
| `wholegame` | | A strip of boards: one game from 12 coins in which the first player always takes the smallest part |
| `games` | `show`: `pairs` or `wins` | A league of four teams as arrows, with a table of all games, or with the number of wins |
| `twoways` | | A king and each other team, one step or two steps away |
| `champion` | `show`: `all` or `only` | A league with a champion: its wins, or why no other team is a king |
| `crowns` | | A league with exactly three kings, with the number of wins of each team |
| `without` | | A draw, and a league without end: two cases without a king |
| `nextking` | | How the proof finds three kings, one after the other |
| `jumps` | | The squares that a knight reaches from the middle of 5 by 5 |
| `opentour` | | A tour of 5 by 5 from the Lean files, drawn as a line |
| `looptour` | | A closed tour of 6 by 6 from the Lean files, with the move back to the start |
| `whichboards` | | A table of small boards: those with a closed tour, and those without |
| `pieces` | | The board of 3 by 4 without two squares, and the three pieces that are left |
| `gluing` | | Two closed tours side by side, before and after the exchange of two steps |
| `tourends` | | The tour of 5 by 5 on a board in two colours, with its two ends |
| `lblock` | | The four squares of a block of 2 by 2, with their names |
| `lturns` | | The four L-shaped tiles |
| `ltiling` | | A covering of 4 by 4 without one square, from the Lean files |
| `lholes` | | 4 by 4 with each of its 16 squares missing, always covered |
| `ltable` | | A table of small boards: always covered, or not |
| `lfive` | | 5 by 5 with two different missing squares |
| `lquarters` | | 8 by 8 cut into quarters, with the tile in the middle |
| `pboard` | `show`: `english`, `french` | A board of peg solitaire, with the numbers of its rows and columns |
| `pline` | | The four ways to put three holes in a line |
| `pjump` | | One jump, before and after |
| `preach` | | The start of a game and its first three jumps, board by board |
| `pwhole` | | A whole game with 31 jumps, from the Lean files |
| `pfive` | | The five last holes on the English board, with the middle empty at the start |
| `pany` | | The last holes on the English board for one other first hole |
| `pfrench` | | The last holes on the French board for one first hole |
| `pthree` | | The French board with three colours, as numbers |
| `psixteen` | | The first empty holes of the French board that work |
| `lamppress` | | One press on a small graph of lamps, before and after |
| `lamplist` | | Three presses, board by board, with one lamp twice |
| `lampoff` | | A position on 3 rows, and the presses that switch it off |
| `lampboard` | | The neighbours of a lamp in the corner, at the edge and inside |
| `lampdrawn` | | Rows of 0 and 1, and the set that they describe |
| `lampsets` | `show`: `4`, `5` | The sets of lamps for the board with 4 or with 5 rows, read from the Lean |
| `lampeven` | | Lit lamps in a set: an odd and an even number |
| `lampall` | | A graph with all lamps lit, and how often each lamp changes |
| `lampthree` | | Three positions on 3 rows, with the lamps to press |
| `lamprule` | `show`: `4`, `5` | A position that can be switched off, and one that cannot, with the numbers in the sets |
| `lampcount` | | One position in 16, and one in 4 |
| `brickturned` | | Two bricks in the plane, one of them turned |
| `brickfill` | | A box in the plane, filled with bricks |
| `brickrows` | | A multiple in space, filled in straight rows |
| `brickchain` | | The sides of four bricks: harmonic or not |
| `bricksides` | | A brick in the plane and one in space |
| `brickboth` | | All small boxes that two bricks fill, and which are multiples |
| `brickcube` | | A cube and a brick: the volume fits, and it is no multiple |
| `bricksome` | | The box 1 by 5 by 6, filled with bricks of 1 by 2 by 3 |
| `domboard` | | A board of 3 by 5 with numbered rows and columns |
| `dompair` | | Two dominoes, one in a row and one in a column |
| `domcover` | | A board without two squares, covered |
| `domcolour` | | A board in two colours, whole and without three squares, with both numbers |
| `domthree` | | Four boards with at most three missing squares |
| `domiff` | | Two boards without three squares: equal numbers with a covering, and other numbers |
| `domeven` | | Which small boards have an even number of squares, and not 4 |
| `domfour` | | Four missing squares beside a corner |
| `energy` | `show`: `bound` or `zoom` | Bars below one line E, or the factor ℓ^(2 − n) in dimension 1, 2 and 3 |
| `blowup` | `show`: `slope`, `points`, `grow` or `T` | 2/(1 − 2t) with its slopes or values, or which T are possible |
| `profile` | `show`: `support`, `powers`, `slope`, `ratio`, `decay`, `pressure` or `carry` | Curves of one variable, with their integrals |
| `shared` | | What two solutions have in common, read from the two conditions of the Lean |

`f` is a function in `FUNCTIONS` of that file; a test compares it with the definition. For `series` and `points`, `f` is a law in `LAWS` there, and the words of the law must stand in the Lean of the card. A `C` that is too small is refused, and so are rounded numbers that do not add up. The card for the source has no picture. The build wants a picture on every other card, or the reason for none in `noPicture`. A card may have two pictures, as a list.

A new type is an entry `{ needs, shows, about, draw }` in a file of `scripts/pictures/`. `about` lists the Lean that must stand on the card. The head of `scripts/human-pictures.mjs` explains the four, and a test asks for a row in this table.

## 5. Data: `lean/human/<id>.json`

`node scripts/human-cards.mjs [<file> …]` checks a file wherever it lies, in a second, and names everything that is wrong. The build runs the same
checks and stops. This is the final format, after the pilot and a try on five files by another writer:

```json
{ "id": "erdos-889-v0-gt-1",
  "cards": [
    { "kind": "definition",
      "title": "The earlier numbers",
      "math": "$v(n,k)$ is the number of primes that divide $n+k$, but only of those that divide none of [[a|$n, n+1, \\dots, n+k-1$.]]",
      "lean": { "from": "v", "mark": { "a": ["i ∈ range k", "n + i"] } },
      "explain": "`range k` holds the numbers $0, 1, \\dots, k-1$, and `i ∈ range k` says that $i$ is one of them.",
      "picture": { "type": "range", "n": 17, "k": 3 },
      "miss": [{ "common": "range-stops-before", "words": "range k", "here": "So Lean tests $n$ itself, and it does not test $n+k$." }],
      "ask": "Are these the same numbers on both sides: with n, and without n + k?" } ] }
```

| Field | Needed | What it is |
|---|---|---|
| `kind` | yes | `definition`, `piece`, `whole` or `source`. In this order, and a definition after those it uses |
| `title` | yes | The heading of the card and its name on the end page: a few words, not a question |
| `math` | yes | The mathematics, with marks `[[a\|…]]`. A full stop or comma after the marked words belongs inside the mark, else it can begin a line |
| `lean.from` | yes | `statement`, or the name of a definition. **The Lean is never copied into the data**: the card shows the whole text from the Lean file |
| `lean.mark` | `definition`, `piece` | For each letter a piece of that Lean, or a list of pieces. Spaces and line breaks count as the same. A piece must occur exactly once: `": [[ℕ∞]] :="` marks only what is inside the brackets, and the rest says which one. Marks may not overlap, and both sides need the same letters. There are three, `a`, `b` and `c`, because only these have a colour; a letter may stand twice |
| `explain` | yes | How to read the marked Lean |
| `picture` | but for `source` | Section 4 |
| `noPicture` | instead of `picture` | Why no picture shows the marked part honestly, in a sentence. The reader does not see it |
| `miss` | no | At most two warnings, see below |
| `ask` | yes | The question, ending in "?". It is also sent as text: `` `code` `` is allowed, `$` is not. Write `x ≥ 1` with the sign itself |
| `unsure` | no | One sentence below the question, for example that "Not sure" is a good answer |

The fields of the picture `interval`, for example `{ "type": "interval", "set": "Ioc", "from": 0, "x": 10.5, "only": "prime" }`:

| Field | Needed | What it is |
|---|---|---|
| `set` | yes | `"Ioc"` (lower end out, upper end in) or `"Icc"` (both in). The Lean of the card must have that `Finset` interval; `Set.Ioc` is refused |
| `from` | yes | The lower end, a natural number. If the Lean has a number there, it must be the same |
| `to` | one of the two | The upper end, a natural number |
| `x` | one of the two | A real number, not negative, where the Lean has `⌊x⌋₊`. The build computes the upper end and draws x on the line. A number that is not whole shows more |
| `only` | no | `"prime"`: only primes get a full dot, where the Lean has `with p.Prime` |

The line shows at most 16 numbers, with the one just beyond each end. The caption and the text alternative are written by the build.

A warning, one of the two forms:

- `{ "common": "<name in common.json>", "words": "range k", "here": "…" }`
- `{ "words": "⌊x⌋₊", "text": "what Lean does", "here": "…" }` where the trap is met in one theorem only. Lean does not check this `text`, so
  prefer `common` for a fact about Lean.

`words` is the Lean that the warning is about. It must occur in the Lean of the card, and may occur more than once. `here` says what the trap does in this
statement. `"level": "changes"` makes it red (section 3); without it, or with `"easy"`, it is yellow. `lean/human/common.json` has the `traps`, each with a
`text` and an `example`, and the `signs`: more rows for "What do the signs mean?". A test sends the examples to the warm Lean, and is skipped with a message
where there is none. It also fails for a trap that no card uses, and for a common sign on a card (such as `∣` or `𝓝`) that has no reading.

**The examples: `lean/human/examples.json`.** One entry for each statement, and the build stops if one is missing or too many:

```json
"fermat-right-triangle": {
  "kind": "tested",
  "words": "Yes: take x = 2, y = 1 and z = 3. Then x⁴ − y⁴ is 15 and z² is 9, so they differ.",
  "tests": [{ "file": "LeanBoard/Vacuity/NumberTheory.lean", "at": "example : (2 : ℤ) ^ 4 - 1 ^ 4 ≠ 3 ^ 2" }],
  "picture": { "type": "grid", "to": 2 } }
```

`words` is plain text without `$` and `` ` ``, at most three sentences of at most 25 words. `at` is the beginning of a `theorem` or an `example` in that file, long enough to
occur once. An `example` has no name in Lean, so its beginning takes that place. The link goes to its line, in the last commit of that file. `picture` is optional, and is
checked against all the Lean that the statement rests on. A test compares `kind` with the table in `research/lean/vacuity.md`. The build does not run these Lean files: that is
`lake build` with the names in `vacuity.md`.

**What the build does by itself.** It finds the definitions: those that the marked Lean uses stand open on the card, all others that the Lean rests on are closed.
Their readings come from `definitions` in `lean/review-guide.json`, and a missing one stops the build. It lists the signs, those of the marked piece first. The card for the source
gets the link from `lean/problems.json`. With a file, `questions` in the guide is no longer shown, and the minutes count the words of the cards.

**Coverage, checked by the build:** on some card a mark must touch each line of the statement, each piece of `lines` in the guide (one line can hold two
hypotheses) and each line of the body of a definition. The name of the theorem does not count. This is a floor: a mark on `.card` covers a line that
also has a condition in it. Whoever writes the cards must still mark every condition.
`node scripts/human-cards.mjs` therefore also warns of each named condition `(hx : …)` that only the card for the whole claim marks, or none. A warning does not stop the build.
It does not see a condition without a name, such as `1 ≤ x →`.

- **Long Lean.** Three or more lines in a row that are far from a mark are left out, with their number, and the whole text is behind "Show all". The first line always
  stays, and a remark next to a mark does not. Without marks the first six lines stay. On the card for the source all definitions are closed.
- **Marks by ear.** A mark begins with "mark a" and ends with "end of a", in text that only a screen reader finds. Browsers do not announce `<mark>`.
- `math`, `explain`, `ask`, `here`: sentences of at most 25 words. A formula or a piece of code counts as one word.
- A theorem without a file keeps today's step 3. `writing.md` says how to write a card.

## 6. What is sent

The same GitHub form as now: the commit, the hashes, the answers, and the reader's lines as "Question 4: …" in the field for remarks. **The address holds
the number and the title of each card, not its question**, and the address of the pages above them. With the whole questions, the 21 cards of
`ns-clay-definitions` took 4,689 characters. With the titles they take about 2,500. The commit, the hashes, the number and the title say exactly which question was
answered: the cards at that commit hold it in full. So a long statement needs no parts. The text to copy has the whole questions. There the old rule for long texts applies: the address stays below 4,000 characters (human-needed, section 10), what is cut is
announced, no answer is cut, and the text to copy is always complete. A test tries the longest lines on every card. An answer counts for these exact hashes only.

## 7. Later

Not tried yet: a real screen reader, Safari and Firefox, and zoom at 200%.

The same cards for a definition or lemma inside a proof, for drafts that are still in doubt, and for the steps of a CentiLEAN outline. Several
readers sharing the cards of one long statement. Not in this change.
