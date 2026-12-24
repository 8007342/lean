---
id: lean/fermat-observations
claim: >
  Fermat's 48 Observations on Diophantus (Œuvres I, pp. 291-342) are mostly problem methods; about
  fifteen state theorems, one (XLV) with a proof sketch. None of the 48 is known to be false, and none
  is open; one (III) fails in a degenerate case by our own inference. In the letters, the claim that every
  2^(2^n) + 1 is prime is false (Euler 1732). Mathlib has twins for the two-squares, four-squares,
  little-theorem, Pell, n = 3 and n = 4 claims; not for three squares, x^2 + 2y^2 / x^2 + 3y^2, y^2 + 2 = x^3,
  or the counting rules of Observation VII.
applies_to: [problem-selection, roadmap, history-page, number-theory, fermat-margin]
tags: [fermat, diophantus, bachet, observations, letters, mathlib, history]
sources:
  - url: https://archive.org/stream/oeuvresdefermat01ferm/oeuvresdefermat01ferm_djvu.txt
    kind: primary
    title: Œuvres de Fermat I (Tannery & Henry, 1891), OCR text, Observations sur Diophante
    year: 1891
    archived: "pending: web.archive.org is blocked by the forge proxy"
    retrieved: 2026-12-23
  - url: https://archive.org/stream/oeuvresdefermat942ferm/oeuvresdefermat942ferm_djvu.txt
    kind: primary
    title: Œuvres de Fermat II, Correspondance (1894), OCR text
    year: 1894
    archived: "pending: web.archive.org is blocked by the forge proxy"
    retrieved: 2026-12-23
  - url: https://archive.org/stream/oeuvresdefermat963ferm/oeuvresdefermat963ferm_djvu.txt
    kind: primary
    title: Œuvres de Fermat III (1896), French translations, OCR text
    year: 1896
    archived: "pending: web.archive.org is blocked by the forge proxy"
    retrieved: 2026-12-23
  - url: https://archive.org/stream/diophantusofalex00heatiala/diophantusofalex00heatiala_djvu.txt
    kind: secondary
    title: T. L. Heath, Diophantus of Alexandria, 2nd ed. (1910), OCR text, Supplement pp. 267-300
    year: 1910
    archived: "pending: web.archive.org is blocked by the forge proxy"
    retrieved: 2026-12-23
  - url: https://www.isa-afp.org/entries/Three_Squares.html
    kind: primary-report
    title: Isabelle AFP, Three Squares Theorem (Danilkin, Chevalier, 2023)
    year: 2023
    archived: "pending: web.archive.org is blocked by the forge proxy"
    retrieved: 2026-12-23
  - url: https://www.isa-afp.org/entries/Polygonal_Number_Theorem.html
    kind: primary-report
    title: Isabelle AFP, Polygonal Number Theorem (Lee, Ye, Koutsoukou-Argyraki, 2023)
    year: 2023
    archived: "pending: web.archive.org is blocked by the forge proxy"
    retrieved: 2026-12-23
authority: mixed
strength: moderate
since: 2026-12-23
last_verified: 2026-12-23
status: current
origin: project
---
# Fermat's Observations on Diophantus and his number-theory letters: a catalogue

Neighbours: `research/lean/fermat-last-theorem.md` (the margin note, the cases, Lean) and
`research/lean/fermat-era-library.md` (what Fermat could read). Plan: `plan/fermat-margin.md`.

## How to read this file

- **[O]** I opened the source itself on 2026-12-23. For the Œuvres this means archive.org's OCR text,
  saved to a scratch directory and parsed there. **Page numbers come from the OCR's running heads**
  (odd pages "OBSERVATIONS SUR DIOPHANTE. 293", even pages "294 ŒUVRES DE FERMAT"). The OCR garbles many
  heads; I filled gaps by counting the heads before and after. They are not checked against the scan images.
- **[H]** Heath, *Diophantus* (1910), OCR text. Heath numbers Diophantus as Tannery does; the Œuvres I
  headings, and this file, use Bachet's numbering (for example Bachet III.22 = Heath III.19, IV.31 = IV.29,
  V.12 = V.9, V.14 = V.11, VI.24 = VI.22).
- **[W]** Wikipedia raw wikitext of the named article, read in part. **[M]** MacTutor's Fermat biography,
  which opened on 2026-12-23 (the neighbour file found it blocked earlier).
- **[L]** Checked in the local Mathlib, `lean/.lake/packages/mathlib` at `58f6e1a` (Lean v4.37.1), by grep
  and by the Local Experts' Mathlib search (`experts_retrieve`, its `mathlib` object). "Not found" means
  neither found it; it does not prove absence.
- **Inf** my own inference. **Not confirmed** I did not see it in a source.
- The Local Experts answered the questions on style and on the plan (they cited
  `research/lean/fermat-last-theorem.md` and `plan/fermat-margin.md`); I then read those two files and
  `research/lean/fermat-era-library.md` directly. I built nothing and ran no Lean.

"1670 p." below is the page of Samuel de Fermat's 1670 edition that the Œuvres prints after each
number; I did not check it against the scans and do not repeat it in the table.

## Dating

**The Observations are undated.** The 1670 edition prints them without dates, and the Œuvres I
headings give no dates. [O] Historians put the margin note (II) "around 1637" (see the neighbour file;
no document fixes it). What the letters let us say, about the content only, never the note itself:

- **Content in letters before 1637:** the polygonal-number theorem (XVIII), the two biquadrates / two cubes
  impossibility (II, XXXIII), sums of cubes in arithmetic progression (XLVIII) and the identity of XLVI
  all appear in the letter to Mersenne of <September 1636>, Œuvres II pp. 65-70. [O] (Wikipedia's "stated
  in 1638" for the polygonal theorem is contradicted by this letter. [W])
- **Content first in letters after 1637:** 4n - 1 not a sum of two squares, and the general rule of XXV-XXVI
  (to Roberval, August 1640, II pp. 203-204 [H]); the counting rules of VII (to Mersenne, 25 December 1640,
  II pp. 213 ff. [O]); y^2 + 2 = x^3 (XLII; letters of 1657). [O]
- Inf: this dates when Fermat *wrote to people* about a result, not when he wrote the note.

## Table 1. The 48 Observations

Kinds: **T** theorem claimed; **TP** theorem with a proof sketch; **M** problem method (a construction,
a new problem solved, a rule for a Diophantine "double" or "triple equality"); **R** remark (on Bachet,
the text, or a limitation). "Proof?" says whether Fermat gave a proof of a *theorem*; for **M** rows it
says whether a construction or worked example is given. Latin words are as printed in Œuvres I, with
OCR errors silently corrected; where I did not extract Fermat's own first words I give the problem's.

| No. | Diophantus (Bachet) | Œuvres I p. | Claim (paraphrase; Latin first words) | Kind | Proof? | Later status | Lean |
|---|---|---|---|---|---|---|---|
| I | Bachet, *Porismata* III, def. 6 | 291 | Three numbers in arithmetic progression make a right triangle (from the middle term and the difference) whose area is their product times the difference. "A tribus numeris in proportione arithmetica…" | R (identity) | Stated; an identity | True (Inf: algebra) | Not formalised as far as found; `ring` closes it (Inf) |
| II | II.8 | 291 | No cube is a sum of two cubes, no fourth power a sum of two fourth powers, no higher power a sum of two like powers; "a truly marvellous proof", margin too narrow. "Cubum autem in duos cubos…" | T | **No** (claimed) | Wiles 1995 (with Taylor); n = 4 Fermat (XLV), n = 3 Euler 1770 (neighbour file) | `FermatLastTheorem` (def, `Mathlib.NumberTheory.FLT.Basic`), `fermatLastTheoremThree`, `fermatLastTheoremFour` [L]; full proofs elsewhere (neighbour file) |
| III | II.10 | 291-292 | Can a number that is a sum of two cubes be split into two *other* (rational) cubes? Difficult, unknown to Bachet and Viète; solved below (IX). "Num vero numerum ex duobus cubis compositum…" | T (as a problem) | Construction in IX | Method works when the curve has a non-torsion point. **Exception (Inf):** 2 = 1 + 1 (and 2c^3) has no other split, since x^3 + y^3 = 2z^3 has only x = y; the note does not exclude it | Not formalised as far as found |
| IV | III.10 | 292 | Four numbers whose pairwise sums plus a given number are squares: see V.30 (XXXI). "Quomodo inveniendi sint quatuor numeri…" | M (pointer) | See XXXI | Fermat's method (rational) | Not formalised |
| V | III.11 | 292 | The same with "minus the given number": see V.31 (XXXII). "Quae notavimus ad 31am Libri V…" | M (pointer) | See XXXII | Fermat's method | Not formalised |
| VI | III.17 | 292-293 | Three squares whose pairwise products plus their sum are squares (explicit solution), and four numbers with that property, via his "triple equality". "Exstat hujus quaestionis Diophanti problema…" | M | Example given | Fermat's method | Not formalised |
| VII | Bachet's commentary on III.22 | 293-297 | A prime 4n + 1 is the hypotenuse of a right triangle once, its square twice, its cube three times…; it and its square are a sum of two squares once, cube and fourth power twice…; rules for how many times a number is a hypotenuse or a sum of two squares, and the inverse problems (smallest number with a given count). Ends with a "hard" problem: 2023 is twice a hypotenuse and 2023 + 2 is a square. "Numerus primus, qui superat unitate quaternarii multiplicem…" | T | **No** (rules with worked examples) | Prime case: Euler 1749 (letter), published 1752-55 [H][W]; the counting rules follow from unique factorisation in ℤ[i] (Inf); who first proved the counts: not confirmed | `Nat.Prime.sq_add_sq` (p % 4 ≠ 3 → sum of two squares), `Nat.sq_add_sq_mul` [L]; the counts: not found |
| VIII | Bachet's commentary on IV.2 | 297-298 | Bachet's (and Viète's) rule for two cubes whose sum is a given difference of cubes has a needless limitation; iterating the operation removes it. "Determinationem operationis iteratione facillime tollimus…" | M | Worked (64, 125) | Fermat's method (chord and tangent, Inf) | Not formalised |
| IX | Same commentary | 298-300 | The same for Bachet's second and third problems; hence a number that is a sum of two cubes can be split into two others in infinitely many ways (example 9 = 8 + 1). "Hujus quaestionis determinationem non esse legitimam…" | M | Worked | See III (exception 2c^3, Inf) | Not formalised |
| X | Bachet's commentary on IV.11 | 300 | Bachet's condition for two cubes whose sum is in a given ratio to the sum of their sides is not general, and he should have said so. "Eadem addenda huic determinationi…" | R | — | — | Not formalised |
| XI | IV.12 | 300-301 | Two fourth powers whose difference equals the difference of their sides: found by his method (rational). "Utrum vero invenire liceat duos quadratoquadratos…" | M | Worked | Fermat's method | Not formalised |
| XII | Bachet's commentary on IV.12 | 301 | x^3 - y^3 = k(x - y) is solvable when k is a square, three times a square, **or a multiple by primes 3n + 1 or their products** (7, 13, 19, 37, 21, 91…). "Determinatio est illegitima, quia non generalis…" | T | **No** ("ex nostra methodo petenda") | True (Inf: k = x^2 + xy + y^2 rationally); primes 3n + 1 as x^2 + 3y^2: Euler, published 1763 [H] | Not found [L] |
| XIII | IV.17 | 301-302 | A more elegant solution of three numbers with sum a square, each square plus the next a square; extends to four numbers. "Elegantius fortasse ita solvetur…" | M | Worked | Fermat's method | Not formalised |
| XIV | IV.18 | 302 | The same reasoning solves IV.18 and extends it to any number of terms. "Eodem quo in superiore quaestione…" | M | Stated | Not checked | Not formalised |
| XV | IV.20 | 302-303 | Three numbers whose pairwise products plus 1, and each plus 1, are squares. "Proponatur invenire tres numeros…" | M | Worked | Not checked | Not formalised |
| XVI | IV.21 | 303 | Four numbers whose pairwise products plus 1 are squares (from 1, 3, 8 and a fourth by triple equality). "Inveniantur tres numeri quilibet…" | M | Worked | Fermat's method | Not formalised |
| XVII | IV.23 | 304 | Solves IV.23 without Diophantus' lemma or a double equality. "Non solum absque lemmate Diophanti…" | M | Worked | Fermat's method | Not formalised |
| XVIII | Bachet's commentary on IV.31 | 305-306 | **Every number is a triangle or a sum of 2 or 3 triangles; a square or a sum of 2, 3 or 4 squares; a pentagon or a sum of up to 5 pentagons; and so on.** The proof "from many abstruse mysteries of numbers" is kept for a book. "Imo propositionem pulcherrimam et maxime generalem…" | T | **No** (promised book) | Squares: Lagrange 1770; triangles: Gauss 1796; all: Cauchy 1813 [H][W] | Squares: `Nat.sum_four_squares` [L]; triangles, general: not found in Mathlib [L]; Isabelle AFP *Polygonal_Number_Theorem* (2023) [O] |
| XIX | IV.35 | 306 | An easier operation for dividing 6 into three parts as required. "Ita facilius fiet operatio…" | M | Worked | — | Not formalised |
| XX | Bachet's commentary on IV.44 | 306-307 | Bachet's trial was inexact; a cube, triangle and square condition can be met with other odd numbers, varying the cubes. "Experientiam non satis exactam fecit Bachetus…" | R/M | Worked | — | Not formalised |
| XXI | Bachet's commentary on IV.45 | 307-308 | Bachet's limitation on double equalities is unworthy: a general rule exists (example 2N + 5 and 6N + 3). Fermat's first words not extracted | R/M | Example | — | Not formalised |
| XXII | V.3 | 308-309 | From V.3: four numbers whose pairwise products plus a given number are squares (by triple equality); solves Bachet's question on III.12 more generally. "Ex hac propositione facile deducetur…" | M | Sketched | Not checked | Not formalised |
| XXIII | V.8 | 309-312 | Can four or more right triangles of equal area be found? Nothing forbids it; constructed for any number, and from any given triangle. "Num vero inveniri possunt quatuor aut etiam plura…" | M | Construction | Fermat's construction (infinitely many, Inf) | Not formalised |
| XXIV | V.9 | 312 | Any number of numbers each of whose square, plus or minus the sum of all, is a square. "Ex supradictis patet posse nos construere…" | M | Via XXIII | Fermat's method | Not formalised |
| XXV | Bachet's commentary on V.12 | 312-313 | **21 is not a sum of two squares even in fractions; generally a number divisible by 3 and not by 9 is not.** "Numerus 21 non potest dividi in duos quadratos in fractis…" | T | Claims "facillime demonstrare possumus"; none given | True; follows from the two-squares theory (Euler) (Inf) | Integer form via `Nat.eq_sq_add_sq_iff` [L]; the rational form: not found |
| XXVI | Same commentary | 313-314 | The true condition for V.12: the given number must not be odd, and twice it plus 1, divided by its greatest square factor, must not be divisible by a prime 4n - 1. "Vera limitatio haec est…" | T | **No** | True (two-squares criterion; Euler) (Inf) | `Nat.eq_sq_add_sq_iff` [L] |
| XXVII | Bachet's commentary on V.14 | 314-315 | Bachet's limit for dividing 1 into three parts each plus a is insufficient (87 fails). True rule: a ≠ 2 mod 8, ≠ 9 mod 32, ≠ 37 mod 128, ≠ 149 mod 512, and so on. Inf: exactly "3a + 1 is not 4^k(8m + 7)", the three-squares criterion (3·2+1 = 7, 3·9+1 = 4·7, 3·37+1 = 16·7, 3·149+1 = 64·7). "Limitatio ipsa Bacheti est insufficiens…" | T | **No** | Three squares: Legendre 1798, Gauss 1801 [W][H] | Not in Mathlib [L] (the Experts' search returned only the two- and four-squares files); Isabelle AFP *Three_Squares* (2023) [O] |
| XXVIII | V.19 | 315-318 | Restores Diophantus' corrupt or missing method for three numbers with cube conditions. "Solutionis modum Diophantus non exprimit…" | M | Worked | — | Not formalised |
| XXIX | V.24 | 318-321 | Reconstructs the solution of V.24 (three squares whose product plus any one is a square), from right triangles. Fermat's first words not extracted | M | Worked | — | Not formalised |
| XXX | V.25 | 321-326 | Long note on V.25 (product minus any one a square); Fermat says he nearly deleted it because his reduction did not fit, but kept it. "Retractanti quae hucusque…" (later in the note) | M | Worked | — | Not formalised |
| XXXI | V.30 | 326-327 | From V.30: four numbers whose pairwise sums plus a given number are squares (example 15). "Hujus quaestionis beneficio…" | M | Worked | — | Not formalised |
| XXXII | V.31 | 327 | The same with "minus". "Quo artificio in superiore quaestione…" | M | Sketched | — | Not formalised |
| XXXIII | V.32 | 327 | Why not seek two fourth powers whose sum is a square? **Impossible**, as our method can show. "Cur autem non quaerat duo quadratoquadratos…" | T | **No** here; follows from the descent of XLV | Proofs by Leibniz (1678), Euler (1747) and Frénicle [W] | `not_fermat_42` (a^4 + b^4 ≠ c^2, a, b ≠ 0) [L] |
| XXXIV | Bachet's commentary on VI.3 | 327-329 | Viète could have used 1 - x^4 in place of x^4 - 1; with "our own method" the smallest triangle whose area plus 5 is a square is (3, 40/3, 41/3), printed 9/3, 40/3, 41/3, with area 20; **another "marginis exiguitas"**: the margin is too small. "Nos peculiari methodo…" | M/R | Example | — | Not formalised |
| XXXV | VI.6 | 329-330 | A method for VI.6 (area plus one leg equals a given number). Fermat's first words not extracted | M | — | Not checked | Not formalised |
| XXXVI | VI.7 | 330-331 | Form the triangle from the given number and 1; infinitely many solutions by his method for double equalities, which also fit the four following problems. "Fingatur triangulum abs dato numero et unitate…" | M | Sketched | — | Not formalised |
| XXXVII | VI.8 and VI.9 | 331 | A new problem can be added: sum of the sides minus the area equals a given number. "Addi potest ex nostra methodo…" | M (problem posed) | **No** | Not checked | Not formalised |
| XXXVIII | VI.10 and VI.11 | 331-332 | Two more problems: hypotenuse plus one leg minus the area given; hypotenuse minus area given. "Addi potest ex nostra methodo…" | M (problems posed) | **No** | Not checked | Not formalised |
| XXXIX | VI.13 | 332-333 | Diophantus gives triangles of one species only; from 3, 4, 5 his method derives infinitely many of other species. "Unius tantum speciei triangula…" | M | Worked | — | Not formalised |
| XL | VI.14 | 333 | A problem "otherwise very difficult" solved by his method (one leg minus the area a square; text partly lost in OCR). "Ex nostra methodo solvetur sequens quaestio…" | M | **No** | Not checked | Not formalised |
| XLI | VI.15 and VI.17 | 333 | A further "very difficult" problem to try: hypotenuse and one leg, each minus the area, squares. "Tentetur beneficio nostrae methodi…" | M (problem posed) | **No** | Not checked | Not formalised |
| XLII | VI.19 | 333-334 | **25 is the only square which, plus 2, makes a cube in integers** (y^2 + 2 = x^3 only y = 5); "certissima demonstratione probare possum"; rationally infinitely many by Bachet's method. "An autem alius in integris quadratus, praeter ipsum 25…" | T | **No** (claimed) | Euler, *Algebra* 1770, argument in a + b√-2 (unverified: from memory, not opened); a rigorous proof via unique factorisation in ℤ[√-2] is standard (Inf); first rigorous proof: not confirmed | Not found [L] |
| XLIII | Bachet's commentary on VI.24 | 334-336 | Where double equalities do not suffice, use **triple equalities**, his invention. "Ubi non sufficiunt duplicatae aequalitates…" | M | Worked | — | Not formalised |
| XLIV | Same commentary | 336-337 | A right triangle whose **hypotenuse and sum of legs are both squares**: 4 687 298 610 289, 4 565 486 027 761, 1 061 652 293 520, formed from 2 150 905 and 246 792; and **"confidenter" these are the smallest** in integers. "Huic de duplicatis aequalitatibus tractatui…" | M + T (minimality) | Construction; minimality **not** proved | Minimality: Lagrange 1777 [H]. Values checked by me: a^2 + b^2 = c^2, c = 2 165 017^2, a + b = 2 372 159^2 (Inf, BigInt). The Œuvres OCR prints the last leg as 1 061 602 293 520: an OCR error | Not found [L] |
| XLV | Bachet's problem 20 on the last question (Bachet VI.26) | 340-341 | **The area of a right triangle in whole numbers cannot be a square.** Descent: two fourth powers whose difference is a square, then two squares whose sum and difference are squares, then smaller ones, impossible. Margin too narrow for every detail. Also: **no triangular number except 1 is a fourth power.** "Area trianguli rectanguli in numeris non potest esse quadratus…" | TP | **Yes, a sketch** (the only one) | Accepted as Fermat's proof (neighbour file; Wirth). Triangular-fourth-power claim: later proof not confirmed | Not in Mathlib as stated; its consequence a^4 + b^4 ≠ c^2: `not_fermat_42` [L]. On our board: `fermat-right-triangle` (x^4 - y^4 = z^2), `lean/LeanBoard/Statements/FermatRightTriangle.lean` |
| XLVI | Bachet's commentary on *De multangulis numeris*, prop. 9 | 341 | n times the next number is twice its triangle; n times the triangle of the next is three times its pyramid; n times the pyramid of the next is four times its triangulo-triangle; and so on: n·C(n+k, k) = (k+1)·C(n+k, k+1) (Inf). "No more beautiful or general theorem"; no room for the proof. "In progressione naturali…" | T | **No** ("nec vacat, nec licet") | True (Inf: algebra); who first proved it in print: not confirmed | `Nat.choose_succ_right_eq` with n := n + k [L] (an instance, Inf) |
| XLVII | Bachet's Appendix II, prop. 27 | 341-342 | Generalises "1 = 1^3, 3 + 5 = 2^3, 7 + 9 + 11 = 3^3 …" to every kind of polygonal number: the next n terms, less (k - 4) times the (n-1)th triangle, make the "column" n·P_k(n). "Hanc propositionem ita constituo magis universalem…" | T | **No** | True (Inf: I checked k = 3 and 5, n ≤ 3, reading the terms as the gnomons 1 + j(k - 2)); reading of "column" is Tannery's footnote | Not found [L] |
| XLVIII | Bachet's Appendix II, prop. 31 | 342 | In the progression a, 2a, …, na the sum of cubes is a^3 times the square of the triangle of n; hence n·(na)^3 < 4 × the sum of the cubes. "Hinc sequitur cubum maximi…" | T | **No** (the 1636 letter has more) | True: Nicomachus' identity scaled (Inf) | Nicomachus: not found [L] (Experts' search: no confident hit) |

Notes to the table:
- Running heads for pp. 289-290 are missing: p. 289 is the half-title (sheet signature "Fermat. — I. 37"),
  so Observations I-III fall on p. 291, which agrees with Wirth's p. 291 for II. [O]
- Œuvres III gives the French translation of all 48 on pp. 241-273 (running heads carry the Œuvres I pages
  in brackets): II on p. 241, XLV on pp. 271-272. [O] This fills the gap left in `fermat-era-library.md`.
- Œuvres III titles XLV "Problème 20 de Bachet sur Diophante, VI, 26" [O]; Œuvres I heads it "Ad problema
  XX commentarii in ultimam quaestionem". This settles the "VI.20 or VI.26" question of the neighbour file:
  problem 20 of Bachet's commentary on VI.26.

## Table 2. Claims in the letters

Letter numbers and pages are Œuvres II, from the OCR's running heads ("XLIV. — 18 OCTOBRE 1640. 209"). [O]
unless marked.

| Claim | Date | Correspondent | Œuvres II | What Fermat says | Later status | Lean |
|---|---|---|---|---|---|---|
| **Little theorem** | 18 Oct 1640 | Frénicle (XLIV) | p. 209 | Every prime measures some power minus 1 of any progression, the exponent divides p - 1, and every multiple of that exponent works; "I would send the proof if it were not too long" | Euler, published 1736 [W] | `ZMod.pow_card_sub_one_eq_one`, `Int.ModEq.pow_card_sub_one_eq_one`, `ZMod.orderOf_dvd_card_sub_one` [L] |
| **Fermat numbers 2^(2^n) + 1 all prime** — **FALSE** | <Aug? 1640> | Frénicle (XLIII) | p. 206 | "Quasi persuadé" that 3, 5, 17, 257, 65537, 4294967297, … are prime; "I do not have the exact proof" | **False:** Euler 1732, 641 × 6 700 417 = 2^32 + 1 [W] | `Nat.fermatNumber` (def) [L]; F_5 composite: not found [L] (trivially `norm_num`, Inf) |
| Same, as a claim with descent | Aug 1659 | Carcavi, *Relation des nouvelles découvertes* (CI) | p. 434 | Listed among negative questions to be proved by descent: "all square powers of 2, plus 1, are prime" | False (as above) | — |
| **Two squares** | 25 Dec 1640 | Mersenne (XLV) | p. 213 | A prime 4n + 1 is a sum of two squares once only, and the counts for its powers, as in Obs. VII | Euler 1749 (letter), published 1752-55 [H][W]; Lagrange 1775 [W] | `Nat.Prime.sq_add_sq`, `Nat.eq_sq_add_sq_iff` [L] |
| Two squares: the negative half | Aug 1640 | Roberval | pp. 203-204 [H] | 4n - 1 is not a sum of two squares even in fractions; a number whose squarefree part has a prime 4n - 1 is not | Follows from Euler (Inf) | `Nat.eq_sq_add_sq_iff` [L] (integers) |
| Two squares, by descent | Aug 1659 | Carcavi (CI) | p. 432 [H] | His descent for primes 4n + 1: a smaller counterexample down to 5 | — | — |
| **Pell challenge** | Feb 1657 | Frénicle (LXXX) | pp. 333-334 | For every non-square N, infinitely many squares y^2 with Ny^2 + 1 square; asks the smallest for 61 and 109, in integers | Brouncker and Wallis, 1657-58 [H]; general proof Lagrange 1768 [W] | `Pell.exists_of_not_isSquare`, `Pell.Solution₁.exists_pos_of_not_isSquare` [L] |
| Pell, "second challenge" | Feb 1657 | Mathematicians (LXXXI), via Digby | pp. 334-335 | Same theorem; examples 149, 109, 433 | As above | As above |
| Pell, by descent | Aug 1659 | Carcavi (CI) | p. 433 | "I prove it by descent applied in a quite special way" | — | — |
| **Polygonal numbers** | <Sep 1636> | Mersenne, for Sainte-Croix (XII) | p. 65 | Every number is 1, 2 or 3 triangles; 1-4 squares; 1-5 pentagons; … "and so on to infinity" | Lagrange 1770, Gauss 1796, Cauchy 1813 [H][W] | See Obs. XVIII |
| Same | 25 Sep 1654 | Pascal (LXXIV) | p. 313 | Same, with the lemmas needed: primes 4n + 1 are two squares; primes 3n + 1 are x^2 + 3y^2; primes 8n + 1, 8n + 3 are x^2 + 2y^2; no right triangle has square area | x^2 + 3y^2: Euler (published 1763); x^2 + 2y^2: Euler, Lagrange [H] | x^2 + 2y^2, x^2 + 3y^2: not found [L] (only `ZMod.exists_sq_eq_neg_two_iff`, a first step) |
| **y^2 + 2 = x^3 and y^2 + 4 = x^3** | 15 Aug 1657 | Digby (LXXXIV) | p. 345 | Only 25 (+2 = 27); only 4 and 121 (+4 = 8, 125), in integers | +2: see Obs. XLII; +4 via ℤ[i] (Inf); first proofs: not confirmed | Not found [L] |
| Same, reply to Wallis | 7 Apr 1658 | Digby (XCI) | p. 375 | Defends these "negative propositions" against Wallis | — | — |
| Same, in the *Relation* | Aug 1659 | Carcavi (CI) | p. 434 | Both, as questions needing a new kind of descent | — | — |
| **x^4 ± y^4 = z^2 variants** | <Sep 1636> | Mersenne (XII) | p. 65 | Problem: two fourth powers whose sum is a fourth power, or two cubes whose sum is a cube | n = 4: Fermat; n = 3: Euler 1770 | `fermatLastTheoremFour`, `not_fermat_42` [L] |
| Same | <June? 1640> | Mersenne, to test Frénicle (XL) | p. 195 | Propose: a right triangle of square area; two fourth powers summing to a fourth power; four squares in arithmetic progression; two cubes summing to a cube. "If he says he tried up to some size, he works by tables" | All impossible; four squares in AP: Euler (not confirmed) | First two: as above; four squares in AP: not found [L] |
| Same | Aug 1659 | Carcavi (CI) | p. 432 | "There is no right triangle whose area is a square", by descent | Fermat (XLV) | On our board: `fermat-right-triangle` |
| **n = 3 challenge** | 15 Aug 1657 | Digby (LXXXIV) | p. 346 | "Find two cubes whose sum is a cube; two cubes whose sum is two other cubes"; in Latin: divide a given cube into two rational cubes | Euler 1770 (gap), neighbour file | `fermatLastTheoremThree` [L] |
| Same | Aug 1659 | Carcavi (CI) | p. 433 | "There is no cube divisible into two cubes", proved by a descent "quite different" from the others | As above | As above |
| First challenge (σ of a cube) | 3 Jan 1657 | Mathematicians (LXXIX) | pp. 332-333 | Find a cube which, with all its aliquot parts, makes a square (343: 1 + 7 + 49 + 343 = 400); and a square whose aliquot sum is a cube | Not checked | Not found |

Letters I did not open: the August 1640 letter to Roberval (cited from Heath), the June 1658 letter to Digby
(Heath: double of a prime 8n - 1 is a sum of three squares, "in the manner of Conon"), the 1643 letters on
Obs. XLIV, and Pascal 29 August 1654 on Fermat numbers. Their pages are Heath's or not confirmed.

## FALSE and OPEN

- **False:** the Fermat-number claim of the letters (1640 "quasi persuadé", no proof; 1659 listed with
  the descent questions). Disproved by Euler in 1732. [W]
- **False with an exception, by my inference only:** Obs. III / IX, "a sum of two cubes can be split into
  two other cubes", fails for 2c^3 (x^3 + y^3 = 2z^3 has only x = y). Fermat's construction does not say so.
  Inf; not found stated in a source.
- **No Observation is known to be false.** Every theorem claimed in the 48 has been proved.
- **Open:** none. The posed-but-unsolved problems (XXXVII, XXXVIII, XL, XLI) are rational problems about
  right triangles; I did not check whether each has been solved, so they are "not checked", not "open".

## Candidates for the board

Elementary to state, interesting, not already on the board (`fermat-right-triangle` has XLV) and not a
one-line Mathlib instance. Ranked; difficulty is my estimate (Inf).

1. **y^2 + 4 = x^3 has only (y, x) = (±2, 2), (±11, 5)** (letters 1657, 1659). Medium: factor in the Gaussian
   integers, which Mathlib has with a Euclidean algorithm (`GaussianInt`); the case y even needs care. A
   natural first step before 2.
2. **y^2 + 2 = x^3 has only (±5, 3)** (Obs. XLII). Medium-hard: needs unique factorisation in ℤ[√-2],
   which Mathlib's `Zsqrtd` does not give for free (not found [L]); a Euclidean-domain instance is the work.
   Fermat said "certissima demonstratione"; Euler's argument is the classic story of a gap.
3. **Primes p ≡ 1 mod 3 are x^2 + 3y^2; primes p ≡ 1, 3 mod 8 are x^2 + 2y^2** (to Pascal 1654; behind
   Obs. XII). Medium: Thue's lemma or descent, from `ZMod.exists_sq_eq_neg_two_iff` and quadratic
   reciprocity in Mathlib. Fills a visible hole next to `Nat.Prime.sq_add_sq`. Possible Mathlib material
   (outward action only with the operator).
4. **No triangular number except 1 is a fourth power** (coda of XLV). Medium-hard: reduces to x^4 - 2y^4 = ±1,
   then descent; fits the Fermat-era library and the calibration of `plan/fermat-margin.md`, since Fermat
   says he found it "by these considerations".
5. **Fermat's counting rule** (Obs. VII): the number of ways n is a sum of two squares, or a hypotenuse, in
   terms of the exponents of its primes 4k + 1. Medium-hard: needs ℤ[i] factorisation and a careful count
   (ordered vs. unordered, zero). The statement is long; a reviewer must read it against the Latin.
6. **21, and any n with 3 ∣ n, 9 ∤ n, is not a sum of two rational squares** (Obs. XXV; general form XXVI).
   Easy-medium: clear denominators, then `Nat.eq_sq_add_sq_iff`. A good "rational vs integer" exercise.
7. **Three squares / Gauss's Eureka** (Obs. XXVII, XVIII): n is a sum of three squares iff not 4^a(8b + 7);
   every n is a sum of three triangular numbers. Hard (Isabelle needed a large development; Mathlib lacks
   it). High value; probably a project of its own.
8. **Fermat's smallest triangle** (Obs. XLIV): no right triangle with hypotenuse and leg-sum both squares is
   smaller than 4 687 298 610 289 (Lagrange 1777). The existence half is a `decide`/`norm_num` check; the
   minimality is hard (descent on 2x^4 - y^4 = z^2).

Quick warm-ups, not ranked: XLVI (an instance of `Nat.choose_succ_right_eq`), XLVII and XLVIII (finite-sum
identities, induction), F_5 = 641 × 6 700 417 (shows the one false claim; `norm_num`).

## Not confirmed

- Pages for XXIX, XXX, XXXV and the end-pages of long notes rest on interpolated running heads.
- Fermat's own first Latin words for XXI, XXIX, XXXV.
- Who first proved y^2 + 2 = x^3 and y^2 + 4 = x^3 rigorously; who first proved the counts of Obs. VII;
  later proof of "no triangular fourth power"; Euler's 1770 argument (from memory, not opened).
- Whether the problems posed in XXXVII-XLI were later solved.
- The minimality claim of XLIV in the 1643 letters (Heath says Lagrange proved it; I read only Heath).
