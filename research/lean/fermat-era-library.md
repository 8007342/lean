---
id: lean/fermat-era-library
claim: >
  What a reader had around 1637 on whole numbers, as statements a Lean library can hold: where each
  source can be read, 33 usable statements (plus 4 later targets and 7 exclusions) with source, Lean
  form and Mathlib name, and a proposed ERA allowlist of 149 names and 3 prefixes for
  lean/FermatEra/allowlist.txt. Every book Fermat used has a full-view
  public-domain scan on Google Books. Most other libraries were blocked by the forge proxy on
  2026-12-23.
applies_to: [fermat-margin, era-allowlist, era-library, history-page]
tags: [fermat, diophantus, bachet, euclid, viete, descent, allowlist, mathlib]
sources:
  - url: https://books.google.com/books?id=62jsEVHjkfEC
    kind: primary
    title: Diophanti Alexandrini Arithmeticorum libri sex (Bachet), Paris, Drouart, 1621
    year: 1621
    archived: "pending: web.archive.org is blocked by the forge proxy"
    retrieved: 2026-12-23
  - url: https://books.google.com/books?id=6QIYIizG_v8C
    kind: primary
    title: Diophanti Alexandrini Arithmeticorum libri sex, cum observationibus D.P. de Fermat, Toulouse, Bosc, 1670
    year: 1670
    archived: "pending: web.archive.org is blocked by the forge proxy"
    retrieved: 2026-12-23
  - url: https://books.google.com/books?id=lxkPAAAAIAAJ
    kind: primary-translation
    title: T. L. Heath, The Thirteen Books of Euclid's Elements, vol. 2 (Books III-IX), Cambridge 1908
    year: 1908
    archived: "pending: web.archive.org is blocked by the forge proxy"
    retrieved: 2026-12-23
  - url: https://books.google.com/books?id=whc699iagAQC
    kind: primary-translation
    title: T. L. Heath, Diophantus of Alexandria, 2nd ed., Cambridge 1910
    year: 1910
    archived: "pending: web.archive.org is blocked by the forge proxy"
    retrieved: 2026-12-23
  - url: https://eudml.org/doc/204000
    kind: primary
    title: Bachet, Problèmes plaisans et délectables, Lyon, Rigaud, 1624 (EuDML record, scan at GDZ Göttingen)
    year: 1624
    archived: "pending: web.archive.org is blocked by the forge proxy"
    retrieved: 2026-12-23
  - url: https://arxiv.org/abs/0902.3623v4
    kind: secondary
    title: C.-P. Wirth, Fermat's only explicitly known proof by descente infinie (TeX source read)
    year: 2010
    archived: "pending: web.archive.org is blocked by the forge proxy"
    retrieved: 2026-12-23
authority: mixed
strength: moderate
since: 2026-12-23
last_verified: 2026-12-23
status: current
origin: project
---
# The Fermat-era library: what a reader had around 1637

For `plan/fermat-margin.md`, parts 1 to 3. The existing checker (`scripts/era_check.lua`,
`lean/EraCheck.lean`) and the BASE part of `lean/FermatEra/allowlist.txt` are already in the
repository. The ERA part of that list is empty, and its header says to fill it from this file.
Section 3 below is written in that list's format, so it can be pasted in once someone has reviewed it.

## How to read this file

- **[O]** I opened the source itself on 2026-12-23. For Google Books this means its Atom record for
  the volume: title, date, language, publisher, page count and `viewability = view_all_pages`. I
  read that record through `books.google.com/books/feeds/volumes/<id>`.
- **[O-meta]** Opened, but only the catalogue record. The page text was refused: Google answered
  "Sorry... automated queries" to every `output=text` request, and WebFetch got HTTP 403.
- **[W]** I saw it only in Wikipedia: the raw wikitext of the named article, fetched on 2026-12-23.
- **[S]** I saw it only in a search-engine summary. Treat it as a lead.
- **[L]** I checked it in the local Mathlib (commit `58f6e1a`) with `#check` through the Lean MCP. The
  signature is the one Lean printed.
- **Inf** marks my own reasoning. **Unverified** marks a page or numbering I could not check.

Page numbers inside the old books are **unverified** unless I name a source for them, because I could
not open any page image.

### What the proxy let through (tested with curl and WebFetch, twice: about 21:37 and 21:47 UTC)

- **Open:** books.google.com (the volume pages and the old GData feed `books/feeds/volumes`; HTML
  search and page text got a captcha, and the `googleapis.com/books/v1` API answered 429, quota),
  arxiv.org (abstracts, PDF and TeX source), en.wikipedia.org (raw wikitext), eudml.org, numdam.org,
  hal.science, github.com.
- **Blocked, both times:** archive.org (including the ia800000 hosts), gallica.bnf.fr,
  gutenberg.org, en.wikisource.org, commons.wikimedia.org, www.wikidata.org,
  mathshistory.st-andrews.ac.uk (MacTutor), e-rara.ch (so doi.org redirects to e-rara fail),
  gdz.sub.uni-goettingen.de, digitale-sammlungen.de, hathitrust.org, loc.gov, persee.fr,
  europeana.eu, clarku.edu (Joyce's Euclid), farside.ph.utexas.edu, rmda.kulib.kyoto-u.ac.jp,
  openlibrary.org, proofwiki.org, old.maa.org, bibnum.publimath.fr, goobi.tib.eu, rcin.org.pl,
  dml.cz, imj-prg.fr, math.mcgill.ca, cambridge.org, jstor.org.

## 1. Sources

Each entry lists the copies I found, whether I opened them, and the language. Copies are listed best
first.

### 1.1 Bachet's Diophantus, Paris 1621 (Greek and Latin)

*Diophanti Alexandrini Arithmeticorum libri sex, et De numeris multangulis liber unus*, Paris,
Hieronymus Drouart, 1621. Greek text with Bachet's Latin translation and his Latin commentary. This
is the book Fermat annotated. [W] Diophantus article. The printer is from the Google record. [O]

| Copy | Opened? | Notes |
|---|---|---|
| Google Books `62jsEVHjkfEC`, https://books.google.com/books?id=62jsEVHjkfEC | [O-meta] | 1621, la, "sumptibus Hieronymi Drouart", 556 pages, full view |
| Google Books `zF1jAAAAcAAJ` | [O-meta] (feed entry only) | 1621, 568 pages, full view |
| Google Books `FI2ahQEUERIC` | [O-meta] (feed entry only) | 1621, 564 pages, full view |
| Kyoto University rare books, https://rmda.kulib.kyoto-u.ac.jp/en/item/rb00028884 | blocked | [S]: Paris imprint, collation [10], 32, 451, 58, [2] |

What it holds for us (Heath's numbering; the place in this edition is **unverified**):
- **Books I to VI**: problems with rational solutions. The ones that matter here are II.8 (split a
  square into two squares), II.9 (split a number that is a sum of two squares into two other
  squares), II.10, III.19 (the product of two sums of two squares), and V.9 (with its condition on
  sums of two squares).
- **The book on polygonal numbers** (*De numeris multangulis*), which proves that 8 times a
  triangular number, plus 1, is a square.
- **Bachet's own notes.** Among them is the claim that every number is a sum of at most four
  squares, on IV.31. That is a claim, not a proof, and the attribution is [S] (Heath, Dickson).

### 1.2 The 1670 Toulouse edition with Fermat's Observations (Greek and Latin)

*Diophanti Alexandrini arithmeticorum libri sex ... cum commentariis C.G. Bacheti V.C. &
obseruationibus D.P. de Fermat senatoris Tolosani; accessit Doctrinae analyticae inuentum nouum,
collectum ex varijs eiusdem D. de Fermat epistolis*, Toulouse, Bernard Bosc, 1670. [O-meta]

| Copy | Opened? | Notes |
|---|---|---|
| Google Books `6QIYIizG_v8C`, https://books.google.com/books?id=6QIYIizG_v8C | [O-meta] | 1670, la, Bosc, 476 pages, full view |
| Google Books `_iGRuJyOtNUC`, `qRYStHignrEC`, `_-n4z26ss4sC` | [O-meta] (feed entries only) | 1670, full view (484, 482 and 470 pages) |
| e-rara (ETH Zürich), doi:10.3931/e-rara-9423 | blocked | DOI cited in [W] Bachet and Diophantus articles |
| EuDML 202866, 203003, https://eudml.org/doc/202866 | [O] (record only; scan at GDZ, blocked) | Jacques de Billy's *Diophanti redivivi* parts 1 and 2, Lyon, Thioly, 1670. A separate book, not the Toulouse edition |

Where things are:
- **The margin note** (Observation II, on II.8) is on p. 61 [S]. It is in Œuvres I p. 291 (Wirth,
  [O] in `research/lean/fermat-last-theorem.md`).
- **Fermat's descent proof** for the right triangle is Observation XLV, on the last question of
  Book VI (Bachet's "problema XX"), at pp. 338-339. Wirth gives this location, and his TeX source
  line 122 reads "XLV (p. 338-339). (Ad problema XX commentarii in ultimam questionem
  Arithmeticorum Diophanti.)" [O]
- **Use for the library.** Do not use this edition as a source of tools. Fermat's notes are his own
  later claims, so they are targets or calibration, never lemmas.

### 1.3 Euclid's Elements, Books VII-IX and X.28-29 (Latin copies of the period; Heath's English)

The numbers are in books VII to IX. In Heath's 1908 translation they are in vol. 2. The lemma on
Pythagorean triples comes after X.28, in vol. 3. Fermat's Latin Euclid would have been
Commandino's (1572) or Clavius's (1574, 1589, 1591...). Inf: I found no record of which copy he
owned.

| Copy | Opened? | Language | Notes |
|---|---|---|---|
| Heath vol. 2 (Books III-IX), Cambridge 1908, Google Books `lxkPAAAAIAAJ`, https://books.google.com/books?id=lxkPAAAAIAAJ | [O-meta] | en | 456 pages, full view, public domain |
| Heath vol. 3 (Books X-XIII), Google Books `xhkPAAAAIAAJ` | [O-meta] (feed entry) | en | 576 pages, full view. Holds X.28 lemmas 1-2 and X.29 |
| Heath vol. 1 (Introduction, Books I-II), Google Books `UhgPAAAAIAAJ` | [O-meta] (feed entry) | en | 550 pages |
| Clavius, *Euclidis Elementorum libri XV*, Rome 1574, Google Books `LNHQy3fWWZQC` | [O-meta] | la | 750 pages, full view. 1589/1591 editions: `xlnsCgupAgoC`, `EMBSAAAAcAAJ` |
| Clavius 1574 on archive.org, `euclidiselemento01eucl` | blocked | la | cited in [W] Euclid's Elements |
| Heath (Dover 1956 reprint), archive.org `thirteenbooksofe00eucl` | blocked | en | cited in [W]. The 1956 Dover text is the 1926 2nd edition: use the 1908 scans |
| Joyce's online Euclid, https://mathcs.clarku.edu/~djoyce/java/elements/bookX/propX29.html | blocked | en | cited in [W] Pythagorean triple |

### 1.4 Viète: *In artem analyticen isagoge* (1591), *Zeteticorum libri quinque* (1593) (Latin)

| Copy | Opened? | Notes |
|---|---|---|
| *In artem analyticem isagoge*, Tours, Mettayer, 1591, Google Books `5lxRAAAAcAAJ`, https://books.google.com/books?id=5lxRAAAAcAAJ | [O-meta] | la, 100 pages, full view. A second 1591 copy: `BWTyywN39KEC` (36 pages) |
| *Opera mathematica*, ed. van Schooten, Leiden, Elzevier, 1646, Google Books `Gt5ZG1P4k3UC`, https://books.google.com/books?id=Gt5ZG1P4k3UC | [O-meta] | la, 562 pages, full view. Holds the Isagoge and the Zetetica. Other copies: `DO1u4LiYD6UC`, `JmBDAAAAcAAJ`. Printed 1646, after 1637, but it collects texts of 1591-1615 |
| *Opera mathematica* 1646 on Gallica, `ark:/12148/bpt6k107597d` | blocked | cited in [W] François Viète |
| *Algebra nova* 1591 on Gallica, `ark:/12148/bpt6k108865t` | blocked | cited in [W] |

I found no separate Google scan of the 1593 *Zeteticorum libri quinque*.

What these books hold for us:
- **The Isagoge** gives the rules of symbolic calculation ("logistice speciosa"): letters for known
  and unknown quantities, and the laws of +, −, × and ÷ on them. Inf: this is the period's warrant
  for `ring`.
- **The Zetetica** solve Diophantus' problems with letters. [W] Viète article: "a collection of
  problems from Diophantus solved using the analytical art".
- I could not check, and did not use as a source, the claim that the Zetetica or the posthumous
  *Notae priores* (1631) compose right triangles, that is, give the product identity of 2.10 in
  general. Unverified.

### 1.5 Bachet, *Problèmes plaisans et délectables qui se font par les nombres* (French)

| Copy | Opened? | Notes |
|---|---|---|
| 2nd ed., Lyon, Rigaud, 1624, EuDML https://eudml.org/doc/204000 | [O] (record and table of contents) | The scan is at GDZ Göttingen, `PPN584201966`, http://gdz.sub.uni-goettingen.de/dms/resolveppn/?PPN=PPN584201966 (blocked). Parts: "Proposition première", Problèmes I-XXV, "Subtilitez des nombres" |
| 1st ed., Lyon, Rigaud, 1612, Google Books `18VZAAAAcAAJ`, https://books.google.com/books?id=18VZAAAAcAAJ | [O-meta] | fr, 194 pages, full view. Other copies: `Zy0PAAAAQAAJ`, `AvNbAAAAcAAJ`. Bachet's own two editions were 1612 (Paris according to Legrand, [S]) and 1624; the Google record says Rigaud |
| 3rd ed., revised by A. Labosne, Paris, Gauthier-Villars, 1874, Google Books `Lgw4AAAAMAAJ` | [O-meta] | fr, 262 pages, full view. Later printings: `D6I-AAAAYAAJ` (1879), `gGp_zPqaT0sC` (1884), `iMU0AQAAMAAJ` (1905) |
| Library of Congress, http://hdl.loc.gov/loc.rbc/general.48833.1 | blocked | cited in [W] Bachet article |

What it holds for us:
- **Bachet's form of Bézout.** Two coprime numbers have a multiple of one that exceeds a multiple of
  the other by 1. [W] Bézout's identity article: "The statement for integers can be found already in
  the work of ... Bachet", citing Tignol. That it is Proposition XVIII of the 1624 edition is [S].
  Inf: it may be in the "Proposition première" block that EuDML lists, not among the Problèmes.
  Unverified.
- **Puzzles.** Guessing a number from its remainders (a Chinese-remainder puzzle) and the weights
  problem. [S] Unverified which problem numbers.

### 1.6 Fermat's letters describing descent (French)

- **The letter.** *Relation des nouvelles découvertes en la science des nombres*, for Huygens, sent
  to Carcavi in August 1659. It is printed in Œuvres de Fermat II, pp. 431-436. [O] Wirth's TeX
  source, lines 776-786: the letter "in which Fermat also lists some theorems and claims to have
  proved them by descente infinie ... was sent to Carcavi in August 1659". Charles Henry reprinted it
  in 1880, pp. 213-216. [S]
- **Œuvres II (Correspondance), 1894**: Google Books `ji98WJZxhTcC`,
  https://books.google.com/books?id=ji98WJZxhTcC. [O-meta] fr, Gauthier-Villars, 531 pages, full
  view. Also `L2pHAAAAYAAJ`. The archive.org copy `oeuvresdefermat02ferm` (cited in [W]) is blocked.
- **Œuvres I, 1891** (Œuvres mathématiques diverses; Observations sur Diophante, in Latin): Google
  Books `sHJLqrguSZ4C`. [O-meta] la, 493 pages. Also `dj40AQAAMAAJ`.
- **Œuvres III, 1896** (Tannery's French translations of the Latin writings, of Billy's *Inventum
  novum*, and of the *Commercium epistolicum*): Google Books `GV6tgxn5evgC`. [O-meta] Wirth cites
  vol. III pp. 325-398 for the *Inventum novum*. [O] TeX source.
- **Fermat's little theorem** is in the letter to Frénicle of 18 October 1640, Œuvres II pp.
  206-212. [W] Fermat's little theorem article, citing the archive.org copy.
- *Varia opera mathematica* (Toulouse, Pech, 1679) on EuDML 204181. [O] (record; scan at GDZ,
  blocked). It contains "Lettres de Monsieur de Fermat". Inf: the Carcavi letter of 1659 is not in
  it; it survived through Huygens's papers. Unverified.

### 1.7 Heath's Diophantus, 1910 (English)

T. L. Heath, *Diophantus of Alexandria: A Study in the History of Greek Algebra*, 2nd ed.,
Cambridge 1910.

- **Google Books** `whc699iagAQC`, https://books.google.com/books?id=whc699iagAQC. [O-meta] en, 418
  pages, full view.
- **archive.org** `diophantusofalex00heatiala` (cited in [W] Diophantus, and found in search). Blocked.
- **Why it matters.** It is the translation to cite for problem numbers. It has an appendix on
  Fermat's notes and on the descent proof.

### 1.8 One secondary source, opened in full

Wirth, arXiv 0902.3623v4: I read the TeX source (`body.tex`). Section "Prerequisites from Number
Theory" lists the Elements results that Fermat's descent proof needs. Wirth says he reconstructed
them "without any help beside Euclid's Elements". They are VII.20-21, 23, 24, 26, 27, 29, 30, 31,
VIII.1, 2 and 14, plus lemmas derived from them (coprime factors of a square are squares, and so on).
Wirth also reports (TeX lines 940-958, citing Bussotti, *From Fermat to Gauss*) that VII.31 is the
one proof by indefinite descent in the Elements. He calls VII.2, X.3 and IX.12-13 "reduction-descents"
(for VII.2 and X.3, the correctness proofs of the Euclidean algorithm). This is the best guide to the
calibration target (plan part 4).

## 2. The statements

Each entry gives:
- **Source.** Book and proposition, Heath's numbering. Page numbers are unverified unless named.
- **Lean.** The plainest statement, over ℕ unless the source needs signs.
- **Mathlib.** The name that states it, [L] checked with `#check`, or "ours" when the library should
  state it in `LeanBoard.FermatEra` and prove it.

Statements marked **(after 1637)** or **(claim only)** go in the library as marked targets, not as tools.

### 2.1 Division, gcd, the algorithm

1. **Division with remainder.** Euclid uses it throughout VII (VII.1-2 subtract the smaller from the
   larger repeatedly).
   - Lean: `n * (m / n) + m % n = m` and `0 < n → m % n < n`.
   - Mathlib [L]: `Nat.div_add_mod`, `Nat.mod_lt`; over ℤ `Int.mul_ediv_add_emod`,
     `Int.emod_nonneg`, `Int.emod_lt_of_pos`, `Int.ediv_emod_unique`.
2. **The Euclidean algorithm and the greatest common measure.** VII.1 (alternate subtraction ending in
   a unit means coprime), VII.2 (find the greatest common measure), VII.3 (of three numbers).
   - Lean: `Nat.gcd m n ∣ m`, `Nat.gcd m n ∣ n`, `k ∣ m → k ∣ n → k ∣ Nat.gcd m n`,
     `Nat.gcd m n = Nat.gcd (n % m) m`.
   - Mathlib [L]: `Nat.gcd_dvd_left`, `Nat.gcd_dvd_right`, `Nat.dvd_gcd`, `Nat.gcd_rec`,
     `Nat.gcd_comm`, `Nat.gcd_mul_left`, `Nat.gcd_eq_left`; `Int.gcd_dvd_left`, `Int.dvd_gcd`,
     `Int.gcd_comm`, `Int.gcd_eq_natAbs`.
3. **Lowest terms.** VII.20-22: numbers in least ratio measure all numbers in the same ratio, and
   numbers prime to one another are the least of their ratio.
   - Lean: `0 < gcd m n → Coprime (m / gcd m n) (n / gcd m n)`, and the "exists" form
     `m = m' * g ∧ n = n' * g ∧ Coprime m' n'`.
   - Mathlib [L]: `Nat.coprime_div_gcd_div_gcd`, `Nat.exists_coprime`, `Nat.exists_coprime'`,
     `Int.exists_gcd_one`, `Int.exists_gcd_one'`, `Int.gcd_div_gcd_div_gcd`.
4. **A divisor of one of two coprime numbers is coprime to the other.** VII.23.
   - Lean: `x ∣ y → Coprime y z → Coprime x z`.
   - Mathlib [L]: `Nat.Coprime.coprime_dvd_left`, `Nat.Coprime.coprime_dvd_right`.
5. **Products of numbers prime to a number are prime to it.** VII.24-26.
   - Lean: `Coprime m k → Coprime n k → Coprime (m * n) k`.
   - Mathlib [L]: `Nat.Coprime.mul_left`, `Nat.Coprime.mul_right`, `Nat.coprime_mul_iff_left`,
     `Nat.Coprime.coprime_mul_left`.
6. **Powers of coprime numbers are coprime.** VII.27.
   - Lean: `Coprime k l → Coprime (k ^ m) (l ^ n)`.
   - Mathlib [L]: `Nat.Coprime.pow`, `Nat.Coprime.pow_left`, `Nat.Coprime.pow_right`.
7. **Cancelling a coprime factor.** VII.19-20 with VII.23-24; Wirth uses it as part of VII.30's
   circle.
   - Lean: `Coprime k m → k ∣ m * n → k ∣ n`.
   - Mathlib [L]: `Nat.Coprime.dvd_of_dvd_mul_left`, `Nat.Coprime.dvd_of_dvd_mul_right`,
     `Nat.Coprime.dvd_mul_left`, `Nat.Coprime.dvd_mul_right`, `Nat.Coprime.mul_dvd_of_dvd_of_dvd`.

### 2.2 Primes

8. **A prime is coprime to every number it does not measure.** VII.29.
   - Lean: `p.Prime → (Coprime p n ↔ ¬ p ∣ n)`.
   - Mathlib [L]: `Nat.Prime.coprime_iff_not_dvd`, `Nat.coprime_primes`, `Nat.coprime_of_dvd`.
9. **Euclid's lemma.** VII.30: if a prime measures a product, it measures one of the factors.
   - Lean: `p.Prime → (p ∣ m * n ↔ p ∣ m ∨ p ∣ n)`.
   - Mathlib [L]: `Nat.Prime.dvd_mul`, `Nat.Prime.dvd_of_dvd_pow`; over ℤ `Int.Prime.dvd_mul'`,
     `Int.Prime.dvd_mul`, `Int.Prime.dvd_pow'`, `Int.Prime.dvd_pow`.
10. **Every number other than 1 has a prime divisor.** VII.31-32. Its proof is the one indefinite
    descent in the Elements (Wirth, after Bussotti).
    - Lean: `n ≠ 1 → ∃ p, p.Prime ∧ p ∣ n`.
    - Mathlib [L]: `Nat.exists_prime_and_dvd`, `Nat.minFac_prime`, `Nat.minFac_dvd`.
11. **Infinitely many primes.** IX.20: "prime numbers are more than any assigned multitude".
    - Lean: `∀ n, ∃ p, n ≤ p ∧ p.Prime`.
    - Mathlib [L]: `Nat.exists_infinite_primes`. `Nat.infinite_setOf_prime` is deprecated in this
      Mathlib for `Nat.infinite_setOfPred_prime`; use the `exists` form.
12. **Unique factorisation, as Euclid IX.14 states it.** "If a number be the least that is measured by
    prime numbers, it will not be measured by any other prime number except those originally
    measuring it." [W] Fundamental theorem of arithmetic, quoting Heath.
    - Lean (ours): `(∀ p ∈ s, p.Prime) → q.Prime → q ∣ ∏ p ∈ s, p → q ∈ s`, for a `Finset ℕ` `s`
      (distinct primes, so the product is their least common multiple). Proof: induction on `s` with
      `Nat.Prime.dvd_mul` and `Nat.prime_dvd_prime_iff_eq`. The general `Prime.dvd_finsetProd_iff`
      [L] (any `CommMonoidWithZero`) states the same, but it is abstract algebra; keep it off the list.
    - **How IX.14 is weaker than the modern theorem**:
      - It speaks only of the least number measured by given primes, a product of distinct primes. It
        says nothing about a number divisible by p², so it says nothing about exponents.
      - It is a statement about which primes divide; it does not compare two factorisations of one
        number. Existence of a factorisation needs VII.31-32 and an induction that Euclid never
        writes.
      - It does not say the multiset of prime factors is unique. That is the modern theorem, first
        stated and proved in general by Gauss (*Disquisitiones* §16, 1801). [W] same article.
    - So the modern `Nat.primeFactorsList_unique` [L] (`l.prod = n → (∀ p ∈ l, p.Prime) →
      l.Perm n.primeFactorsList`), `Nat.factorization`, `Nat.eq_of_factorization_eq` and
      `UniqueFactorizationMonoid.factors_unique` [L] are **not period-correct as stated**. Inf:
      Fermat in fact used "coprime factors of a square are squares" (no. 14), which follows from
      VII-VIII without the full theorem (Wirth's reconstruction via VIII.2).
13. **A square measures a square exactly when the side measures the side.** VIII.14 (VIII.15 for
    cubes).
    - Lean: `n ≠ 0 → (a ^ n ∣ b ^ n ↔ a ∣ b)`.
    - Mathlib [L]: `Nat.pow_dvd_pow_iff`, `Int.pow_dvd_pow_iff`.
14. **Coprime numbers whose product is a square are squares.** Derived: Wirth's "additional lemma
    one", from VIII.2 and VII.20-27. Fermat's descent needs it.
    - Lean (ours): `Coprime a b → a * b = c ^ 2 → ∃ x y, a = x ^ 2 ∧ b = y ^ 2`.
    - Mathlib [L]: `Int.sq_of_gcd_eq_one` (`a.gcd b = 1 → a * b = c ^ 2 → ∃ a0, a = a0 ^ 2 ∨ a = -a0
      ^ 2`). Its own proof goes through `GCDMonoid` (`exists_associated_pow_of_mul_eq_pow` [L]). The
      statement is period-correct; the route is not. Proposal: state and prove the ℕ form as ours,
      from nos. 3-9, so the checker sees only listed names.
15. **Even and odd.** IX.21-34: sums and products of even and odd numbers. For example, IX.21: a sum
    of even numbers is even; IX.23: an odd count of odd numbers sums to odd; IX.28: odd × even is
    even; IX.29: odd × odd is odd.
    - Lean: `Even (m + n) ↔ (Even m ↔ Even n)`, `Even (m * n) ↔ Even m ∨ Even n`, `n % 2 = 0 ∨ n % 2
      = 1`.
    - Mathlib [L]: `Nat.even_or_odd`, `Nat.even_add`, `Nat.even_sub`, `Nat.even_mul`,
      `Nat.odd_mul`, `Nat.even_pow`, `Nat.even_add_one`, `Nat.even_iff`, `Nat.odd_iff`,
      `Nat.mod_two_eq_zero_or_one`; `Int.even_or_odd`, `Int.even_add`, `Int.even_mul`,
      `Int.even_pow`, `Int.even_iff`, `Int.odd_iff`, `Int.not_even_iff_odd`,
      `Int.emod_two_eq_zero_or_one`, `Int.emod_two_eq`.
16. **Squares are 0 or 1 after dividing by 4; odd squares leave 1.** Implicit in Diophantus V.9 (no.
    23). It is a remainder computation of the IX.21-34 kind.
    - Lean: `Odd x → x ^ 2 % 4 = 1`, or `∀ x < 4, x ^ 2 % 4 ≠ 3` by `decide` with `Nat.pow_mod`.
    - Mathlib [L]: `Int.sq_emod_four_eq_one_of_odd` (the old name `Int.sq_mod_four_eq_one_of_odd` is
      deprecated), `Int.four_dvd_add_or_sub_of_odd`, `Nat.pow_mod`, `Nat.add_mod`, `Nat.mul_mod`,
      `Nat.mod_mod_of_dvd`, `Int.emod_emod_of_dvd`.
17. **Geometric series and even perfect numbers.** IX.35 (sum of a geometric progression) and IX.36
    (if 2ⁿ − 1 is prime, then 2ⁿ⁻¹(2ⁿ − 1) is perfect). Not needed for Fermat's descent. Listed
    because Fermat's 1640 work on 2ⁿ − 1 starts here.
    - Lean (ours): `(∑ i ∈ range n, 2 ^ i) + 1 = 2 ^ n`.
    - Mathlib [L]: `Nat.Perfect` exists. `Nat.perfect_two_pow_mul_mersenne_of_prime` is not in
      Mathlib [L]. Inf: it is in Mathlib's `Archive` (Theorems100), which this project does not
      build.

### 2.3 Pythagorean triples and squares

18. **Euclid's construction of Pythagorean triples.** X.28 Lemma 1 ("to find two square numbers such
    that their sum is also square"): if uv is a square and u, v have the same parity, then uv + ((u −
    v)/2)² = ((u + v)/2)². In triple form: (m² − n²)² + (2mn)² = (m² + n²)². Euclid gives this
    direction only, a construction.
    - Lean: `PythagoreanTriple (m^2 - n^2) (2*m*n) (m^2 + n^2)` over ℤ, by `ring`.
    - Mathlib [L]: `PythagoreanTriple` (a def: `x * x + y * y = z * z`), `pythagoreanTriple_comm`.
      Also `Nat.sq_sub_sq`, `sq_sub_sq`.
19. **Every primitive triple has that form.** The completeness direction. It is not in Euclid as a
    statement. It is derivable from VII-VIII with nos. 9, 14, 15: Wirth's Lemma "even one" and the
    paragraph after it ([O] TeX lines 1385-1460). Fermat uses it in Observation XLV. Mark it
    "derived, period-correct".
    - Lean: `PythagoreanTriple x y z → Int.gcd x y = 1 → x % 2 = 1 → 0 < z → ∃ m n, x = m^2 - n^2 ∧
      y = 2*m*n ∧ z = m^2 + n^2 ∧ Int.gcd m n = 1 ∧ (m % 2 = 0 ∧ n % 2 = 1 ∨ m % 2 = 1 ∧ n % 2 = 0) ∧
      0 ≤ m`.
    - Mathlib [L]: `PythagoreanTriple.coprime_classification'` (exactly this),
      `PythagoreanTriple.coprime_classification`, `PythagoreanTriple.classification`,
      `PythagoreanTriple.even_odd_of_coprime`, `PythagoreanTriple.gcd_dvd`. Inf: Mathlib proves them
      through rational points on the unit circle over ℚ. That is Diophantus II.8's own method, so the
      route is acceptable.
20. **Split a square into two squares.** Diophantus II.8 (the margin note's problem). Rational
    solutions from a line through a point of the circle.
    - Lean (ours, over ℚ): `k^2 + 1 ≠ 0 → (2*k*a/(k^2+1))^2 + ((k^2-1)*a/(k^2+1))^2 = a^2`, by
      `field_simp; ring`.
    - Mathlib: none needed.
21. **Split a sum of two squares into two other squares.** Diophantus II.9. The same chord method
    through the point (a, b) of x² + y² = a² + b².
    - Lean (ours, ℚ): an explicit `ring` identity.
    - Mathlib: none.
22. **The product of two sums of two squares is a sum of two squares, in two ways.** Diophantus
    III.19 (65 = 5 · 13 = 1² + 8² = 4² + 7²). [W] Brahmagupta-Fibonacci identity: "first appeared
    in Diophantus' Arithmetica (III, 19)".
    - Lean: `(a^2+b^2)*(c^2+d^2) = (a*c-b*d)^2 + (a*d+b*c)^2`, in any commutative ring, by `ring`.
    - Mathlib [L]: `sq_add_sq_mul_sq_add_sq` (CommRing), `Nat.sq_add_sq_mul` (ℕ, existential).
23. **No number of the form 4n + 3 is a sum of two squares.** Diophantus. [W] Diophantus article: "He
    also noticed that numbers of the form 4n + 3 cannot be the sum of two squares". Heath ties it to
    the condition in V.9. Unverified: I could not open Heath's page.
    - Lean: `x^2 + y^2 ≠ 4*n + 3`, from no. 16 by `omega` after taking remainders.
    - Mathlib: no single name found; prove ours with `Nat.pow_mod`, `Nat.add_mod` and `decide`.
24. **Twice a sum of two squares is a sum of two squares, and the converse.** Diophantus uses
    this (2(a² + b²) = (a + b)² + (a − b)²). A `ring` identity.
    - Mathlib [L]: `Int.sq_add_sq_of_two_mul_sq_add_sq`.
25. **Polygonal numbers.** Diophantus, *De numeris multangulis* (in the 1621 volume): 8 · n(n+1)/2 + 1
    = (2n + 1)².
    - Lean (ours): `8 * (n * (n + 1) / 2) + 1 = (2 * n + 1) ^ 2` (`Nat.div` with evenness, or state
      it as `4 * (n * (n+1)) + 1 = (2*n+1)^2` by `ring`).
    - Mathlib: none needed.

### 2.4 Bachet

26. **Bachet's form of Bézout.** Problèmes plaisans (1624), the proposition [S: XVIII]: if a and b are
    coprime, some multiple of a exceeds some multiple of b by 1.
    - Lean (ours, ℕ): `Coprime a b → 1 < b → ∃ x y, a * x = b * y + 1`.
    - Mathlib [L]: `Nat.exists_mul_mod_eq_one_of_coprime` (`n.Coprime k → 1 < k → ∃ m < k, n * m %
      k = 1`). This is Bachet's statement, and its proof is by remainders. The signed Bézout
      `Nat.gcd_eq_gcd_ab` and `Int.gcd_eq_gcd_ab` [L] (with `Nat.gcdA`, `Nat.xgcd`) state it with
      negative coefficients. Inf: allow them as bookkeeping (Bachet's x, y are what `gcdA`, `gcdB`
      compute, up to sign). The ℕ form is the faithful one.
27. **Remainder puzzles (Chinese remainder for small moduli).** Problèmes plaisans [S; problem number
    unverified].
    - Lean: `Coprime n m → ∃ k, k ≡ a [MOD n] ∧ k ≡ b [MOD m]`.
    - Mathlib [L]: `Nat.chineseRemainder` (a def returning a subtype). Nice to have, not needed for
      the calibration.
28. **Congruence as bookkeeping.** The period said "leaves the same remainder"; the notation ≡ is
    Gauss's (1801). Allow the predicate and its algebra as a way of writing `%`.
    - Mathlib [L]: `Nat.ModEq`, `Int.ModEq`, `Nat.ModEq.refl`, `Nat.ModEq.symm`, `Nat.ModEq.trans`,
      `Nat.ModEq.add`, `Nat.ModEq.mul`, `Nat.ModEq.pow`, `Int.ModEq.pow`, `Nat.modEq_iff_dvd`.

### 2.5 Descent

29. **Descent as an argument form.** Fermat, Observation XLV (1670 edition pp. 338-339), and the
    Carcavi letter of August 1659 (Œuvres II pp. 431-436). Euclid's VII.31 is the ancient
    instance. In Lean it is well-founded induction on ℕ, or "take the least counterexample".
    - Lean: `(∀ n, (∀ m < n, P m) → P n) → ∀ n, P n`; or: if `∃ n, P n`, there is a least such n.
      Descent proper: `(∀ n, P n → ∃ m < n, P m) → ∀ n, ¬ P n`.
    - Mathlib [L]: `Nat.strong_induction_on`, `Nat.strongRecOn`, `WellFounded.induction`,
      `Nat.lt_wfRel`, `Nat.find`, `Nat.find_spec`, `Nat.find_min`, `Nat.find_min'`. The last form is
      ours: a three-line lemma from `Nat.strong_induction_on`, and the library should state it in
      Fermat's words.

### 2.6 Order and size (bookkeeping a 1637 reader used without comment)

30. **A divisor of a positive number is no larger.** VII definitions: "a part is less than the
    whole".
    - Mathlib [L]: `Nat.le_of_dvd`, `Int.le_of_dvd`, `Int.natAbs_le_of_dvd_ne_zero`,
      `Nat.eq_zero_of_dvd_of_lt`, `Nat.dvd_one`.
31. **Squares and powers grow with their sides.** Implicit everywhere in descent.
    - Mathlib [L]: `Nat.pow_lt_pow_left`, `Nat.pow_le_pow_left`, `Nat.pow_lt_pow_iff_left`,
      `Nat.pow_left_injective`, `Nat.pow_left_strictMono`, `Nat.mul_self_lt_mul_self`,
      `Nat.mul_self_le_mul_self_iff`.
32. **Facts about 1, 2 and the primes.** 1 is not a prime (Euclid VII def. 11 counts from 2); 2 and 3
    are prime; every prime other than 2 is odd.
    - Mathlib [L]: `Nat.not_prime_one`, `Nat.prime_two`, `Nat.prime_three`, `Nat.Prime.two_le`,
      `Nat.Prime.pos`, `Nat.Prime.ne_zero`, `Nat.Prime.eq_two_or_odd`, `Nat.Prime.eq_two_or_odd'`,
      `Nat.Prime.odd_of_ne_two`, `Nat.Prime.eq_one_or_self_of_dvd`, `Nat.dvd_prime`,
      `Nat.prime_dvd_prime_iff_eq`, `Nat.Prime.mul_eq_prime_sq_iff`.
33. **Signs, as bookkeeping.** The period did not accept negative solutions (Descartes's "false
    roots", 1637). Writing a − b with a ≥ b is period-correct. Allowing ℤ to carry the signs is fair
    if every statement in the library is about positive numbers.
    - Mathlib [L]: `Int.natAbs_eq`, `Int.natAbs_mul`, `Int.natAbs_pow`, `Int.natAbs_dvd_natAbs`,
      `Int.natAbs_dvd`, `Int.isCoprime_iff_gcd_eq_one`, `Int.gcd_eq_one_iff`, `Nat.Coprime.isCoprime`.

### 2.7 Claims and results just after 1637 (targets, not tools)

34. **Fermat's little theorem, 1640, his own.** Letter to Frénicle, 18 October 1640 (Œuvres II
    206-212, [W]). This is three years after the margin note, so it is "Fermat's own, just after
    1637". Euler gave the first published proof (1736).
    - Lean: `p.Prime → Coprime n p → n ^ (p - 1) ≡ 1 [MOD p]`.
    - Mathlib [L]: `Nat.ModEq.pow_card_sub_one_eq_one`, `Int.ModEq.pow_card_sub_one_eq_one`,
      `ZMod.pow_card_sub_one_eq_one`, `ZMod.pow_card`.
    - Proposal: allow it only in a second list (`allowlist-1640.txt`, `include`-ing the first). Never
      in the calibration with n = 4, where it is not needed.
35. **Two squares theorem**: an odd prime is a sum of two squares iff it is 1 mod 4. Fermat's claim
    (letter to Mersenne, 25 December 1640). Euler's proof is from 1747-49.
    - Mathlib [L]: `Nat.Prime.sq_add_sq`, `Nat.eq_sq_add_sq_iff`,
      `Nat.eq_sq_add_sq_of_isSquare_mod_neg_one`, `ZMod.sq_add_sq`. **Forbidden.**
36. **Four squares**: Bachet's conjecture on IV.31, claimed by Fermat, proved by Lagrange in 1770.
    - Mathlib [L]: `Nat.sum_four_squares`, `Int.exists_sq_add_sq_add_one_eq_mul`. **Forbidden.**
37. **n = 4**: a⁴ + b⁴ ≠ c². This is Fermat's Observation XLV, so it is the calibration target.
    - Mathlib [L]: `not_fermat_42`, `Fermat42`, `fermatLastTheoremFour`. **Forbidden** in proofs.
      `FermatLastTheoremFor` and `FermatLastTheoremWith` may appear in statements only.

### 2.8 What Fermat could NOT have (keep off the list)

38. **Complex numbers as a tool.** Cardano (1545) and Bombelli (1572) used square roots of negatives
    as formal devices in solving cubics. Inf: never in number theory before Euler. Forbid
    `Complex.*` and `GaussianInt` [L] (= `Zsqrtd (-1)`).
39. **Rings like ℤ[√−3] and ℤ[ζ_p].** Euler 1770 (n = 3), Lamé and Kummer 1847. Forbid `Zsqrtd.*`,
    `NumberField.*`, `IsCyclotomicExtension.*`, `CyclotomicField`, and the FLT-3 file
    (`fermatLastTheoremThree*`).
40. **Unique factorisation in such rings, and abstractly.** Lamé's error. Forbid
    `UniqueFactorizationMonoid.*`, `GCDMonoid`-level lemmas (`exists_associated_pow_of_mul_eq_pow`),
    `Ideal.*`, class groups, `IsDedekindDomain`.
41. **Any analysis.** ℝ, limits, continuity, calculus, measure, `Filter`, `Topology`, `Real.*`. Fermat
    had adequality (maxima and minima, around 1636), but it is irrelevant here. Inf.
42. **Gauss and after.** Congruence classes as a ring (`ZMod` field lemmas), quadratic reciprocity and
    the Legendre symbol (`legendreSym`, `ZMod.isSquare_neg_one_iff`), primitive roots, `orderOf` and
    Lagrange's theorem in groups, Euler's φ theorem (`Nat.ModEq.pow_totient` [L], 1763), Wilson
    (1770), Pell (`Pell.*`, Lagrange 1768), `padicValNat`, Bernoulli numbers.
43. **Polynomial number theory.** `Polynomial.*` beyond what `ring` uses, Mason-Stothers
    (`Polynomial.abc`).
44. **Algorithmic decision procedures that are not bookkeeping.** `native_decide` adds the axiom
    `Lean.ofReduceBool`. Forbid it. Plain `decide` (the kernel evaluates) is allowed.

That gives 44 numbered entries:
- **33 statements the library can hold** (nos. 1-33);
- **four targets** dated after 1637 or held as claims (nos. 34-37). Only no. 34 is usable, and only
  in a later list;
- **seven exclusions** (nos. 38-44).

## 3. The allowlist (proposed ERA part)

Format: that of `lean/FermatEra/allowlist.txt`. It is meant to be pasted under `# ----- ERA`. It
assumes the BASE part as it stands.

Three remarks on BASE first, because they decide what ERA can mean:

- **`prefix Int.` in BASE admits everything in `Int.*`.** That includes
  `Int.exists_sq_add_sq_add_one_eq_mul` (from Lagrange's four squares, 1770),
  `Int.ModEq.pow_card_sub_one_eq_one` (1640), `Int.sq_of_gcd_eq_one` (proved through GCDMonoid),
  `Int.natAbs_euclideanDomain_gcd` and the whole `Int.Prime.*` family. [L] all exist. Proposal:
  replace `prefix Int.` with `prefix Int.Linear.`, `prefix Lean.Omega.` (already there) and an
  explicit list of the core `Int` lemmas omega leaves. To collect that list, run omega on a corpus of
  goals and print the constants. Until then, a reviewer must read every `Int.` name in a proof by eye.
- **The tactics need more names than BASE has.** I compiled `linarith`, `nlinarith`, `positivity`,
  `decide` and `simp` on small goals and walked the proof terms, including our `_proof_` auxiliaries
  ([L], 2026-12-23). They leave:
  - `Mathlib.Tactic.Linarith.*` (`lt_irrefl`, `mul_neg`, `mul_nonpos`, `add_lt_of_neg_of_le`,
    `sub_nonpos_of_le`, `zero_lt_one`), `Mathlib.Tactic.Ring.Common.*` and `Mathlib.Meta.Positivity.*`;
  - a few order lemmas from the root namespace (`neg_neg_of_pos`, `lt_of_not_ge`,
    `mul_nonneg_of_nonpos_of_nonpos`, `pow_nonneg`, `zero_le`, `Right.add_pos_of_nonneg_of_pos`,
    `add_zero`, `contravariant_lt_of_covariant_le`);
  - many instance and structure-projection names (`Int.instCommRing`, `StarOrderedRing.toIsOrderedRing`,
    `IsOrderedRing.toPosMulMono`, ...).

  Proposal: the checker admits any constant that is an instance or a class projection (they name no
  theorem). Only theorems and defs are listed.
- **`simp` without `only` brings in the whole simp set.** The checker would refuse those names, which
  is correct, but it costs attempts. Tell the agent: `simp only [listed lemmas]`.

```
# ---------------------------------------------------------------- ERA
# The mathematics of 1637, from research/lean/fermat-era-library.md. Numbers in brackets are that file's section 2.

# Tactic bookkeeping beyond BASE: linarith/nlinarith certificates, positivity, the order lemmas they leave.
prefix Mathlib.Tactic.Linarith.
prefix Mathlib.Meta.Positivity.
neg_neg_of_pos
lt_of_not_ge
mul_nonneg_of_nonpos_of_nonpos
pow_nonneg
zero_le
Right.add_pos_of_nonneg_of_pos
add_zero
zero_add
mul_one
one_mul
contravariant_lt_of_covariant_le
Nat.decidableExistsLT
instDecidableNot
instDecidableAnd

# [1] Division with remainder: Euclid VII, passim.
Nat.div_add_mod
Nat.mod_lt
Nat.mod_two_eq_zero_or_one
Nat.add_mod
Nat.mul_mod
Nat.pow_mod
Nat.mod_mod_of_dvd

# [2] Euclid's algorithm, the greatest common measure: VII.1-3.
Nat.gcd
Nat.gcd_dvd_left
Nat.gcd_dvd_right
Nat.dvd_gcd
Nat.gcd_rec
Nat.gcd_comm
Nat.gcd_mul_left
Nat.gcd_eq_left
Nat.lcm
Nat.Coprime.lcm_eq_mul

# [3]-[7] Numbers prime to one another: VII.20-27.
Nat.Coprime
Nat.Coprime.gcd_eq_one
Nat.Coprime.symm
Nat.coprime_comm
Nat.coprime_one_left
Nat.Coprime.eq_one_of_dvd
Nat.coprime_div_gcd_div_gcd
Nat.exists_coprime
Nat.exists_coprime'
Nat.Coprime.coprime_dvd_left
Nat.Coprime.coprime_dvd_right
Nat.Coprime.mul_left
Nat.Coprime.mul_right
Nat.coprime_mul_iff_left
Nat.Coprime.coprime_mul_left
Nat.Coprime.pow
Nat.Coprime.pow_left
Nat.Coprime.pow_right
Nat.Coprime.dvd_of_dvd_mul_left
Nat.Coprime.dvd_of_dvd_mul_right
Nat.Coprime.dvd_mul_left
Nat.Coprime.dvd_mul_right
Nat.Coprime.mul_dvd_of_dvd_of_dvd
Nat.Coprime.gcd_mul_left_cancel

# [8]-[11], [32] Primes: VII.29-32, IX.20, VII def. 11.
Nat.Prime
Nat.Prime.two_le
Nat.Prime.pos
Nat.Prime.ne_zero
Nat.not_prime_one
Nat.prime_two
Nat.prime_three
Nat.Prime.eq_one_or_self_of_dvd
Nat.dvd_prime
Nat.prime_dvd_prime_iff_eq
Nat.coprime_primes
Nat.Prime.coprime_iff_not_dvd
Nat.coprime_of_dvd
Nat.Prime.dvd_mul
Nat.Prime.dvd_of_dvd_pow
Nat.Prime.mul_eq_prime_sq_iff
Nat.Prime.eq_two_or_odd
Nat.Prime.eq_two_or_odd'
Nat.Prime.odd_of_ne_two
Nat.exists_prime_and_dvd
Nat.minFac
Nat.minFac_prime
Nat.minFac_dvd
Nat.exists_infinite_primes

# [13] VIII.14-15: a square measures a square iff the side measures the side.
Nat.pow_dvd_pow_iff

# [15] Even and odd: IX.21-34.
Even
Odd
Nat.even_or_odd
Nat.even_add
Nat.even_sub
Nat.even_mul
Nat.odd_mul
Nat.even_pow
Nat.even_add_one
Nat.even_iff
Nat.odd_iff

# [18]-[19] Pythagorean triples: Euclid X.28 lemma 1; completeness derived from VII-VIII (Wirth), used by Fermat.
PythagoreanTriple
pythagoreanTriple_comm
PythagoreanTriple.coprime_classification
PythagoreanTriple.coprime_classification'
PythagoreanTriple.classification
PythagoreanTriple.even_odd_of_coprime
PythagoreanTriple.gcd_dvd
Nat.sq_sub_sq
sq_sub_sq

# [22], [24] Sums of two squares: Diophantus III.19 and the doubling identity.
sq_add_sq_mul_sq_add_sq
Nat.sq_add_sq_mul

# [26]-[28] Bachet's Bezout; remainders and their notation.
Nat.exists_mul_mod_eq_one_of_coprime
Nat.gcd_eq_gcd_ab
Nat.gcdA
Nat.gcdB
Nat.xgcd
Nat.chineseRemainder
Nat.ModEq
Nat.ModEq.refl
Nat.ModEq.symm
Nat.ModEq.trans
Nat.ModEq.add
Nat.ModEq.mul
Nat.ModEq.pow
Nat.modEq_iff_dvd

# [29] Descent: well-founded induction on the natural numbers, least counterexample.
Nat.strong_induction_on
Nat.strongRecOn
WellFounded.induction
WellFounded.fix
Nat.lt_wfRel
Nat.find
Nat.find_spec
Nat.find_min
Nat.find_min'

# [30]-[31] Order and size: a part is less than the whole; squares grow with their sides.
Nat.le_of_dvd
Nat.eq_zero_of_dvd_of_lt
Nat.dvd_one
Nat.dvd_sub
Nat.dvd_add_right
Nat.pow_lt_pow_left
Nat.pow_le_pow_left
Nat.pow_lt_pow_iff_left
Nat.pow_left_injective
Nat.pow_left_strictMono
Nat.mul_self_lt_mul_self
Nat.mul_self_le_mul_self_iff
Nat.exists_eq_add_of_le
Nat.exists_eq_add_of_lt
Nat.sub_add_cancel
Nat.le_antisymm
Nat.pos_of_ne_zero
Nat.mul_le_mul
dvd_mul_right
dvd_mul_left
dvd_trans
Dvd.dvd.mul_left
Dvd.dvd.mul_right

# The rationals, for Diophantus' own solutions [20]-[21] (field_simp on ℚ): positive fractions were his numbers.
Rat
prefix Rat.
```

Names kept out on purpose. A reviewer adds them only with a reason.
- `Int.sq_of_gcd_eq_one` and `exists_associated_pow_of_mul_eq_pow` (no. 14): prove the ℕ form as ours.
- `Prime.dvd_finsetProd_iff`, `Prime.dvd_prod_iff` (no. 12): abstract `Prime`.
- `Nat.primeFactorsList_unique`, `Nat.factorization*`, `UniqueFactorizationMonoid.*` (no. 12): the
  modern theorem, not IX.14.
- `Nat.ModEq.pow_card_sub_one_eq_one`, `ZMod.*` (no. 34): 1640, a separate list.
- Everything in 35-44.

`Int.*` versions of nos. 1-16 (`Int.mul_ediv_add_emod`, `Int.Prime.dvd_mul'`, `Int.even_mul`,
`Int.sq_emod_four_eq_one_of_odd`, `Int.gcd_eq_gcd_ab`, ...) are all [L] and period-correct. They are
admitted today by BASE's `prefix Int.`. If that prefix is narrowed, list them here by name.

The list above has 149 names and 3 prefixes (`Mathlib.Tactic.Linarith.`, `Mathlib.Meta.Positivity.`,
`Rat.`). Of the 149, 14 are tactic bookkeeping and 135 are mathematics. I checked all 149 against the
local Mathlib with `Environment.contains` on 2026-12-23, and every one exists. [L]

### Which tactics, and why that is fair

Every tactic below writes a proof term of ordinary lemmas. The checker sees those lemmas, so a tactic
cannot smuggle in mathematics that the list refuses. None of them adds knowledge a 1637 reader lacked.

| Tactic | Allow? | Why it is fair |
|---|---|---|
| `ring`, `ring_nf` | yes | Commutative-ring normalisation is Viète's *logistice speciosa* (Isagoge, 1591): expanding and collecting letters. Identities like nos. 18, 22, 24 are exactly what Diophantus and Viète verified by hand. |
| `omega` | yes | Linear arithmetic over ℕ and ℤ with `%` and `/` by numerals is the even/odd and remainder bookkeeping of IX.21-34. It knows no primes and no squares. |
| `linarith` | yes | Adding inequalities with positive weights: Euclid's common notions ("if equals are added to equals..."). |
| `nlinarith`, `positivity` | yes | Multiply hypotheses in pairs, and check that a sum of squares and positives is positive. Period-correct inequality reasoning. The checker still sees every lemma. |
| `norm_num` | yes, without extensions beyond arithmetic | Computing with numerals. `norm_num` extensions for `Nat.Prime` leave `Mathlib.Tactic.NormNum.Prime` lemmas: checking that 13 is prime by trial division is something Euclid's reader could do. The extensions for Legendre symbols must not be used (their lemmas are not listed, so the checker refuses them). |
| `decide` | yes | The kernel evaluates a finite check (for example squares mod 4, no. 16). It is a table worked out by hand. |
| `native_decide` | no | Adds the axiom `Lean.ofReduceBool`, outside the three standard axioms. |
| `simp only [listed]` | yes | Rewriting with named, listed lemmas. |
| plain `simp`, `aesop`, `exact?`, `grind` | allowed but discouraged | Their output is checked like any other proof, but they reach for unlisted lemmas and waste attempts. |
| `field_simp` | only on ℚ | Diophantus' solutions are fractions. Clearing denominators is his own method. |

## 4. Open points

- Page numbers in the 1621 and 1670 books, and Heath's pages for V.9 and the 4n + 3 remark: open
  the Google scans by hand, from a browser that Google does not refuse. The volume ids are above.
- Bachet's Bézout: confirm the proposition number and its exact words in the 1624 edition. The GDZ
  scan is blocked; the 1612 Google scan may not have it, since the 1624 edition was enlarged from 172
  to 247 pages [S]. The 1874 Labosne edition (`Lgw4AAAAMAAJ`) reprints 1624 with notes.
- BASE's `prefix Int.` (section 3): decide before the calibration run. As it stands, the calibration
  could pass with `Int.sq_of_gcd_eq_one` without a reviewer noticing.
- Archive copies: all pending, because web.archive.org is blocked.
