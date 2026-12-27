---
id: lean/fermat-last-theorem
claim: >
  Fermat's margin note survives only through his son's 1670 edition. Fermat's one surviving proof is
  the right-triangle descent, which gives n = 4. On 2026-12-23 two machine-made Lean proofs of the full
  theorem are published (Anthropic, September 2026; OpenAI via Beal, December 2026), the Imperial FLT
  project is still sorried, and the small classical cases (Germain, n = 5 by elementary means,
  x^4 - y^4 = z^2) are the useful work for this project.
applies_to: [problem-selection, roadmap, history-page, number-theory]
tags: [fermat, flt, lean4, mathlib, history, descent, sophie-germain, kummer]
sources:
  - url: https://en.wikipedia.org/wiki/Fermat%27s_Last_Theorem
    kind: tertiary
    title: Fermat's Last Theorem (raw wikitext)
    year: 2026
    archived: "pending: web.archive.org is blocked by the forge proxy"
    retrieved: 2026-12-23
  - url: https://arxiv.org/abs/0902.3623
    kind: secondary
    title: C.-P. Wirth, Fermat's only explicitly known proof by descente infinie (arXiv 0902.3623v4)
    year: 2010
    archived: "pending: web.archive.org is blocked by the forge proxy"
    retrieved: 2026-12-23
  - url: https://github.com/ImperialCollegeLondon/FLT/tree/86225c8a025d5407116db2fa120845c56600b885
    kind: primary-report
    title: Imperial College London FLT project (commit 86225c8)
    year: 2026
    archived: "pending: web.archive.org is blocked by the forge proxy"
    retrieved: 2026-12-23
  - url: https://github.com/anthropics/fermats-last-theorem/tree/6e837e75355538c7f80bab5b956861e86c4eacc2
    kind: primary-report
    title: Fermat's Last Theorem in Lean 4, Anthropic (commit 6e837e7)
    year: 2026
    archived: "pending: web.archive.org is blocked by the forge proxy"
    retrieved: 2026-12-23
  - url: https://github.com/leanprover-community/flt-regular/tree/9f051cbeef5201c29c04e33b6061585c5521d2aa
    kind: primary-report
    title: FLT for regular primes (commit 9f051cb)
    year: 2026
    archived: "pending: web.archive.org is blocked by the forge proxy"
    retrieved: 2026-12-23
  - url: https://github.com/batchatco/flt-vandiver/tree/99b4dc0923b25b73173b5dec84c79aff1166f947
    kind: primary-report
    title: flt-vandiver, with SophieGermain.lean (commit 99b4dc0)
    year: 2026
    archived: "pending: web.archive.org is blocked by the forge proxy"
    retrieved: 2026-12-23
authority: mixed
strength: contested
since: 2026-12-23
last_verified: 2026-12-23
status: current
origin: project
---
# Fermat's Last Theorem: the margin, the known cases, and Lean

## How to read this file

- **[O]** I opened the source itself on 2026-12-23.
- **[W]** I saw it only in Wikipedia (the raw wikitext of the named article).
- **[L]** I found it in the local Mathlib, `lean/.lake/packages/mathlib` at commit `58f6e1a`
  (Lean v4.37.1). "Not found" means a name search found nothing. It does not prove absence.
- **Inf** marks my own inference.
- **Unverified** marks a claim I saw only in a search-engine summary or could not open.

I built no Lean project and ran no checker for this file. "Proved in Lean" below means "the named
repository says so, and I read the statement".

The forge proxy refused these hosts by both curl and fetch: archive.org, gallica.bnf.fr,
mathshistory.st-andrews.ac.uk (MacTutor), fr.wikisource.org, commons.wikimedia.org, lindahall.org,
joh.cam.ac.uk, old.maa.org, thenextweb.com, xenaproject.wordpress.com. numdam.org and eudml.org were
reachable, but I did not search them. So I saw no scan of the 1621 or 1670 book.

## 1. The margin note

- The book was Bachet's Latin edition of Diophantus' *Arithmetica*, published in 1621. [W]
  https://en.wikipedia.org/wiki/Fermat%27s_Last_Theorem (section "Fermat's conjecture")
- The note stands next to Problem II.8: split a given square into two squares. Diophantus solves
  it for 16 = (16/5)^2 + (12/5)^2. [W] same article; https://en.wikipedia.org/wiki/Diophantus_II.VIII
- The Latin text, as Wikipedia gives it (citing Œuvres de Fermat I, and Manin and Panchishkin 2007,
  p. 341). [W]

  > Cubum autem in duos cubos, aut quadratoquadratum in duos quadratoquadratos & generaliter nullam
  > in infinitum ultra quadratum potestatem in duas eiusdem nominis fas est dividere cuius rei
  > demonstrationem mirabilem sane detexi. Hanc marginis exiguitas non caperet.

- The translation, from the same place. [W]

  > It is impossible to separate a cube into two cubes, or a fourth power into two fourth powers, or
  > in general, any power higher than the second, into two like powers. I have discovered a truly
  > marvelous proof of this, which this margin is too narrow to contain.

- The date is "around 1637". Wikipedia cites Dickson 1919 p. 731, Singh, and Aczel. [W] No source I
  opened gives a document that fixes the year. Inf: the year is a historians' estimate, not a date
  on the page.
- Wirth names the note "Observation II" and cites Œuvres de Fermat (1891ff.), Vol. I, p. 291. [O]
  https://arxiv.org/pdf/0902.3623 (section 4.5)
- How we know: after Fermat died in 1665, his son Clément-Samuel published a new edition in 1670
  with his father's comments. [W] same article, citing Singh pp. 62-66.
- Wirth gives the 1670 title: "Diophanti Alexandrini Arithmeticorum Libri Sex ... Cum Commentariis
  C. G. Bacheti V. C. & observationibus D. P. de Fermat Senatoris Tolosani", Bernard Bosc, Toulouse,
  1670. [O] https://arxiv.org/pdf/0902.3623 (references)
- The infobox caption of the Wikipedia article calls the printed note "Observatio Domini Petri de
  Fermat". [W]
- Fermat's own annotated copy is lost; it existed in 1670. Unverified: I saw this only in a search
  summary of https://www.lindahall.org/pierre-de-fermat/ and https://www.joh.cam.ac.uk/node/2312,
  and both pages were blocked.
- Scans: Wikipedia shows a photo of II.8 in the 1621 edition (file `Diophantus-II-8.jpg`) and of
  the note in the 1670 edition (file `Diophantus-II-8-Fermat.jpg`). [W] I could not open Commons,
  archive.org or Gallica to get a scan with a stable URL. Unverified.

## 2. What Fermat proved, and who proved the rest

### Fermat: n = 4

- Fermat's one surviving proof uses infinite descent. It shows that a right triangle with integer
  sides cannot have a square area. [W] (citing Dickson 1919 pp. 615-616)
- Wikipedia says this proof is equivalent to: x^4 - y^4 = z^2 has no primitive integer solutions.
  This gives n = 4, since a^4 + b^4 = c^4 is c^4 - b^4 = (a^2)^2. [W]
- Wirth calls it "the only proof of Pierre Fermat by descente infinie that is known to exist
  today", and "more a proof sketch than a proper mathematical proof". [O]
  https://arxiv.org/abs/0902.3623 (abstract)
- Where it is: Wirth puts it in Observation XLV, "on Diophantus' Problem XX" of Book VI, at
  [Diophantus 1670, Vol. VI, p. 338f.] and Œuvres I p. 340f. [O] https://arxiv.org/pdf/0902.3623
  (sections 1 and 4.3). Wikipedia's picture file is named `Diophantus-VI-24-20-Fermat.png` and says
  pp. 338-339 of the 1670 edition. [W]
- The brief I was given says "Arithmetica VI.26". The source I opened says Problem XX of Book VI. I
  did not resolve this. Inf: the two numbers may come from different editions' numbering
  (Bachet's versus Tannery's). Unverified.
- Wirth quotes the Latin start. [O] same PDF, section 4.3:

  > Si area trianguli esset quadratus, darentur duo quadratoquadrati quorum differentia esset
  > quadratus; unde sequitur dari duo quadratos quorum et summa et differentia esset quadratus.

- The proof ends with its own margin remark. In Wirth's translation: "The smallness of the margin
  forbids to insert the proof completely and with all detail." [O] same PDF, section 4.5.

### Later cases

- n = 3: Euler, 1770, in *Vollständige Anleitung zur Algebra*. The proof had a major gap, but Euler
  had proved the missing lemma elsewhere, so he is usually credited. [W]
- n = 5: Legendre and Dirichlet, independently, around 1825. [W]
- n = 14: Dirichlet, 1832 (Crelle 9, 390-393). [W]
- n = 7: Lamé, 1839; simplified by Lebesgue in 1840. [W]
- n = 6 and n = 10 have their own proofs too (Kausler, Thue, Breusch 1960, and others). [W]
- Sophie Germain: if an auxiliary prime q exists such that no two nonzero p-th powers differ by 1
  mod q, and p is not a p-th power mod q, then case I holds for p (p does not divide xyz). Legendre
  attributed it to her in 1823. [W] https://en.wikipedia.org/wiki/Sophie_Germain%27s_theorem
- Inf: q = 2p + 1 prime is the classical special case. Then the p-th powers mod q are 0 and ±1, so
  both conditions hold.
- Germain proved case I for every odd prime below 270, per Wikipedia citing Aczel p. 57. [W]
- Kummer proved both cases for all regular primes. The irregular primes below 270 are 37, 59, 67,
  101, 103, 131, 149, 157, 233, 257, 263. [W] Wikipedia gives 1847 for Lamé's failed proof, which
  assumed unique factorisation. [W]
- Wiles announced in 1993; the gap was fixed with Taylor; both papers appeared in 1995
  (Wiles, Annals 141; Taylor and Wiles, Annals 141). [W] I did not open the papers.

### Why historians doubt the "marvelous proof"

These are the sources' words, not mine.

- Fermat set n = 3 and n = 4 as challenges to Mersenne, Pascal and Wallis, but never the general
  case. In his last thirty years he never mentioned the general proof again. [W] (citing Ribenboim
  2000 and van der Poorten 1996, Notes and Remarks 1.2)
- "Van der Poorten suggests that while the absence of a proof is insignificant, the lack of
  challenges means Fermat realised he did not have a proof; he quotes Weil as saying Fermat must have
  briefly deluded himself with an irretrievable idea." [W] This is Wikipedia's paraphrase, not
  Weil's own words. I did not open van der Poorten or Weil.
- "Fermat's proof would have had to be elementary by comparison, given the mathematical knowledge of
  his time." [W]
- Lamé's 1847 attempt failed on unique factorisation. [W] Inf: this is the error most often
  guessed for Fermat, but no source I opened says Fermat made it.
- Wirth notes Fermat's one claim known to be wrong: that every 2^(2^n) + 1 is prime, which he also
  said he could prove. Wirth then writes: whether Fermat's FLT proof "was also faulty for bigger n,
  or whether Fermat ... invented yet another method for this proof, is still an open question". [O]
  https://arxiv.org/pdf/0902.3623 (section 6). So Wirth, at least, leaves it open.

## 3. Lean status

### Local Mathlib [L]

All paths are under `lean/.lake/packages/mathlib/Mathlib/NumberTheory/FLT/`.

| Name | File:line | What it says |
|---|---|---|
| `FermatLastTheoremWith` | `Basic.lean:50` | no a^n + b^n = c^n with a, b, c nonzero in a semiring R |
| `FermatLastTheoremFor` | `Basic.lean:54` | the same over ℕ |
| `FermatLastTheorem` | `Basic.lean:64` | `∀ n ≥ 3, FermatLastTheoremFor n`, a `def`, not proved |
| `FermatLastTheoremFor.mono` | `Basic.lean:84` | m ∣ n and FLT for m give FLT for n |
| `fermatLastTheoremFor_iff_int` | `Basic.lean:148` | ℕ and ℤ versions agree |
| `not_fermat_42` | `Four.lean:259` | `a ^ 4 + b ^ 4 ≠ c ^ 2` for a, b ≠ 0 |
| `fermatLastTheoremFour` | `Four.lean:269` | `FermatLastTheoremFor 4` |
| `FermatLastTheorem.of_odd_primes` | `Four.lean:278` | FLT for all odd primes gives FLT |
| `fermatLastTheoremThree_case_1` | `Three.lean:74` | case I for n = 3 over ℤ |
| `fermatLastTheoremThree` | `Three.lean:758` | `FermatLastTheoremFor 3`, via ℤ[ζ₃] |
| `Polynomial.abc` | `MasonStothers.lean:57` | Mason-Stothers |
| `Polynomial.flt_catalan` | `Polynomial.lean:195` | Fermat-Catalan for polynomials |
| `fermatLastTheoremWith'_polynomial` | `Polynomial.lean:236` | FLT over k[X] when 3 ≤ n and n ≠ 0 in k |

- The docstring of `FermatLastTheorem` points to the Imperial project. [L] `Basic.lean:56-63`
- Not found by name search: Sophie Germain's theorem (only "Sophie Germain's identity" in
  `Mathlib/Algebra/Ring/Identities.lean:55`), regular primes, n = 5, n = 7, and x^4 - y^4 = z^2. [L]

### Imperial College FLT project

Commit `86225c8` (2026-12-21), https://github.com/ImperialCollegeLondon/FLT. All [O].

- README: "An ongoing multi-author open source project to formalise a proof of Fermat's Last
  Theorem". Led by Kevin Buzzard; EPSRC grant until September 2029. The route is "a modern variant
  of the original Wiles/Taylor-Wiles proof, borrowing heavily from the ideas of Khare and
  Wintenberger". `README.md`
- The first goal is to reduce FLT "to a collection of several far more complex mathematical claims,
  all of which were known by the end of the 1980s", hoped for by September 2029. `GENERAL.md:33`
- `FermatsLastTheorem.lean` proves `PNat.pow_add_pow_ne_pow`, and its `#guard_msgs` records the
  axioms `[knownin1980s, propext, sorryAx, Classical.choice, Quot.sound]`. The file says the
  EPSRC phase "will be complete when `sorryAx` is no longer mentioned". So it is not yet complete.
- `FLT/Proof.lean` is the spine. `B2_implies_B1`, `B3_implies_B2` and `B4_implies_B3` are proved
  terms; `B4_proof` (the Frey curve's p-torsion is reducible) is `sorry` at `FLT/Proof.lean:98-99`.
- `knownin1980s` is a tactic "like `sorry`", allowed only for results Buzzard can prove from pre-1990
  literature. `FLT/Assumptions/KnownIn1980s.lean:12-41`. Example: Mazur's irreducibility,
  `FLT/FreyCurve/Mazur.lean:30`, closed by `knownin1980s` with the comment "this is in Serre's 1987
  Duke paper".
- A word search found 70 lines containing `sorry` in 24 `.lean` files of that commit. Inf: some may
  be in comments; I did not classify them.
- The blueprint at https://imperialcollegelondon.github.io/FLT/blueprint/ opened. I read only its
  table of contents: reductions, Frey packages, reducibility of the p-torsion, an overview,
  automorphic forms, and miniprojects (Frobenius elements, adeles, Haar characters, Fujisaki's lemma,
  quaternion algebras). A Verso blueprint also sits in `blueprint-verso/` in the repository.

### Other Lean formalisations (GitHub repository search, language Lean, 2026-12-23)

| Repository @ commit | What I read |
|---|---|
| `anthropics/fermats-last-theorem` @ `6e837e7` | README states `theorem fermat_last_theorem (n : ℕ) (hn : 3 ≤ n) (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : a ^ n + b ^ n ≠ c ^ n`; `FinalCheck.lean` guards the axioms `[propext, Classical.choice, Quot.sound]` and derives `flt_mathlib : FermatLastTheorem`. Lean 4.33.1. The README reports a comparator verdict and a second kernel (nanoda). It says the sources "were produced by AI agents" and adapt parts of the Imperial project and flt-regular. [O] |
| same, announcement | "In 11 days, working largely autonomously, Claude produced the first end-to-end, computer-checked proof of FLT", 13 million lines; Buzzard is quoted calling it an "extraordinary autoformalization achievement". Dated 2026-09-04. [O] https://www.anthropic.com/research/formalizing-fermats-last-theorem |
| `b-mehta/OpenAIproofs` @ `3a83dd7` | A trimmed port of `openai/math`. `OAI/NumberTheory/Beal/FermatLastTheorem.lean` proves `theorem fermatLastTheorem : FermatLastTheorem` from Mathlib's n = 3 and n = 4 plus a Beal-signature result for p ≥ 5. [O] I did not open `openai/math` itself (exists, commit `25d68c0`). |
| `AndrewVSutherland2/FLTspeedrun` @ `70ba79c` | A contest to shorten a Lean proof of `FermatLastTheorem`. It counts 13,499,329 lines for Anthropic's proof and 176,218 for OpenAI's (December 2026). [O] README |
| `leanprover-community/flt-regular` @ `9f051cb` | `theorem flt_regular {p : ℕ} [Fact p.Prime] (hreg : IsRegularPrime p) (hodd : p ≠ 2) : FermatLastTheoremFor p` at `FltRegular/FltRegular.lean:21`; `IsRegularNumber` is coprimality with the class number of ℚ(ζ_n), `FltRegular/NumberTheory/RegularPrimes.lean:29`. No `sorry` found by word search. [O] |
| `riccardobrasca/KummerCriterion` @ `624f47e` | `KummerCriterion`: p regular iff p divides no numerator of B_2, ..., B_{p-3} (`KummerCriterion/BernoulliFast/PrimesUpTo100.lean:39`); `fermatLastTheoremFor_le100_of_ne_irregular` for 2 < n ≤ 100, n ≠ 37, 59, 67, 74 (`.../FermatLastTheoremUpTo100.lean:47`). [O] |
| `batchatco/flt-regular-extended` @ `16a41eb` | `FermatLastTheoremFor q` for regular primes 17 ≤ q < 350 by kernel `decide`, e.g. `Reg/Flt107.lean:14`. [O] |
| `batchatco/flt-vandiver` @ `99b4dc0` | `caseI_of_auxiliaryPrime` at `FltVandiver/SophieGermain.lean:187`: the Germain/Legendre auxiliary-prime criterion for case I. `caseI_37` uses `native_decide` (line 238). Lean 4.31.0. [O] |
| `riccardobrasca/flt3` | Description: "Proof in Lean of Fermat Last Theorem for exponent 3", last push 2024-06-25. Inf: it is likely the origin of Mathlib's `Three.lean`. Unverified (description only). |
| `rwbarton/lean-elementary-number-theory` | "Ancient Lean proof of FLT for n=4". Description only. Unverified. |
| `Master-Norna/formal-proof-of-fermats-last-theorem` | Description says the p ≥ 5 case "still relies on two axioms". Description only. Unverified. |

- I found no Lean repository for n = 5 or n = 7 by elementary means, or for x^4 - y^4 = z^2. A
  text search of the downloaded repositories above found no `x ^ 4 - y ^ 4 = z ^ 2` pattern. [O]
  GitHub code search needs a login, so this is weak evidence. Inf.
  **Corrected on 27 December 2026:** there is one for x^4 - y^4 = z^2, `not_fermat_4_minus` by joelcanary (19 November 2026).
- Buzzard's wider reaction ("tells us nothing about mathematics", none of it can enter Mathlib) came
  only through search summaries of thenextweb.com and others. Unverified.

## 4. Candidates for this project

Sizes are Inf, rough, in Lean lines on top of Mathlib.

1. **Fermat's right-triangle theorem / x^4 - y^4 = z^2.** Statement: no nonzero integers with
   x^4 - y^4 = z^2; equivalently no Pythagorean triangle has square area. Mathlib has only the sum
   form `not_fermat_42` [L] and `Mathlib/NumberTheory/PythagoreanTriples.lean` [L]. Not found in the
   Lean repositories above. Best fit: it is Fermat's own proof and pairs with the history page.
   Size: 300-600 lines, reusing the descent shape of `Four.lean`.
2. **Sophie Germain, special case q = 2p + 1.** Statement: p an odd prime, 2p + 1 prime, ¬ p ∣ abc
   ⟹ a^p + b^p ≠ c^p. Not in Mathlib [L]. The general criterion exists in `batchatco/flt-vandiver`
   [O], so this would be a second, independent proof. Size: 400-800 lines (Barlow relations, then a
   mod-q count). The q = 2p + 1 step itself is short: p-th powers mod q lie in {0, 1, -1}.
3. **Case I for n = 5** (and 7, 11, 13 with q = 11, 29, 23, 53). Follows from item 2 with q = 11, or
   from the general criterion with a finite check. Small once item 2 exists: under 100 lines each.
4. **FLT for n = 6 from n = 3.** In Mathlib it is one line:
   `FermatLastTheoremFor.mono (by norm_num : 3 ∣ 6) fermatLastTheoremThree`. [L] Trivial, so only
   useful as a teaching card. n = 10 and n = 14 need n = 5 and n = 7, which Mathlib lacks; flt-regular
   gives them via regularity [O], but that is not elementary.
5. **FLT for n = 5 by Dirichlet-Legendre descent.** Not found in Lean by elementary means. Large:
   perhaps 1500-3000 lines (ℤ[√5] arithmetic and a two-case descent). A real project, not a card.

## 5. An honest paragraph

No source I opened expects a short elementary proof of the full theorem. Wikipedia says the
specific-exponent proofs "became ever more complicated as p increased", so "it seemed unlikely that
the general case ... could be proved by building upon the proofs for individual exponents" (citing
Edwards 1996 p. 74). [W] It also says that even if Friedman's grand conjecture gives a proof in
elementary function arithmetic, "such a proof need be 'elementary' only in a technical sense and
could involve millions of steps, and thus be far too long to have been Fermat's proof" (citing
McLarty 2021). [W] Weil's view, via van der Poorten, is that Fermat "deluded himself". [W] Wirth
alone, of what I opened, leaves the question formally open. [O] The two complete Lean proofs of
2026 are machine-made and run to 176,218 and 13.5 million lines. [O] FLTspeedrun README. Inf: the
value for this project is the known cases (items 1-3 above) and a history page built on the margin
note, the 1670 edition and the descent, not a new attempt at the theorem.
