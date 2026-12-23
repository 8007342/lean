# The Fermat-era library: sources

What Fermat could read around 1637, where a public-domain scan of it is, and which statements of it the library
(`lean/LeanBoard/FermatEra/Library/`) holds. Plan: `plan/fermat-margin.md`. Collected 2026-12-23 by one research agent;
every landing page below was opened (HTTP 200). Citations were checked against archive.org's OCR text of Heath's
*Thirteen Books* (1908), Heath's *Diophantus* (1910) and Tannery & Henry, *Œuvres de Fermat* I (1891); page numbers
come from the running heads of that text, **not from the scan images**. Check them against the scans before relying
on them.

## Scans

| Work | Year | Scan | Note |
|---|---|---|---|
| Bachet, *Diophanti Alexandrini Arithmeticorum libri sex* | Paris 1621 | [Drouart imprint](https://archive.org/details/bub_gb_51W6ivEmBZQC), [Cramoisy imprint](https://archive.org/details/bub_gb_VLtUd1XY8ToC) | The book Fermat annotated. OCR too poor to give pages. |
| *Diophanti … cum observationibus D. P. de Fermat*, ed. Samuel de Fermat | Toulouse 1670 | [Naples copy](https://archive.org/details/bub_gb_TbE_3aglZl4C), [Rome copy](https://archive.org/details/bub_gb_yx9VIgeaCEYC) | Also `bub_gb_WyzWlCX-pqUC`, `bub_gb_ijB2wMyhl3AC`. |
| Euclid, ed. Clavius, 2nd ed. | Rome 1589 | [Sevilla copy](https://archive.org/details/ARes41505) | |
| Euclid, ed. Clavius, 4th ed. | Rome 1603 | [vol.](https://archive.org/details/bub_gb_qEtcuNGaxT8C), [*Posteriores libri 9*](https://archive.org/details/bub_gb_NmfE7SYYyt0C) | |
| Euclid "ad exemplaria Clavii" | Cologne 1607 | [scan](https://archive.org/details/bub_gb_p9mRmBvWmtwC) | A reprint, not the Rome edition. |
| Heath, *The Thirteen Books of Euclid's Elements* | 1908 | [I](https://archive.org/details/bub_gb_UhgPAAAAIAAJ), [II (VII–IX)](https://archive.org/details/bub_gb_lxkPAAAAIAAJ), [III (X–XIII)](https://archive.org/details/thirteenbookseu01heibgoog) | The English we quote. |
| Viète, *In artem analyticem isagoge* | Tours 1591 | [scan](https://archive.org/details/bub_gb_BWTyywN39KEC) | |
| Viète, *Opera mathematica*, ed. van Schooten | Leiden 1646 | [scan](https://archive.org/details/bub_gb_25iHrtJpy9oC) | After 1637; collects the earlier works. |
| Bachet, *Problèmes plaisans et délectables* | Lyon 1612 | [Ghent copy](https://archive.org/details/bub_gb_Zy0PAAAAQAAJ), [other](https://archive.org/details/bub_gb_18VZAAAAcAAJ) | The 2nd ed. of 1624 was not found. |
| Maurolico, *Opuscula mathematica* (with *Arithmeticorum libri duo*) | Venice 1575 | [scan](https://archive.org/details/bub_gb_Mk-MNxHKSdAC) | For induction; OCR unreadable. |
| Tannery & Henry, *Œuvres de Fermat* I (Observations sur Diophante) | 1891 | [UConn](https://archive.org/details/oeuvresdefermat01ferm), [Wellesley](https://archive.org/details/oeuvresdefermat901ferm) | |
| *Œuvres de Fermat* II (Correspondance) | 1894 | [Wellesley](https://archive.org/details/oeuvresdefermat942ferm), [UConn](https://archive.org/details/oeuvresdefermat02ferm) | UConn metadata says 1891 wrongly. |
| Heath, *Diophantus of Alexandria* | 1910 | [scan](https://archive.org/details/diophantusofalex00heatiala) | Tannery's numbering. |

Not found: Commandino's Euclid (1572), the 1624 *Problèmes plaisans*. Hosts: gallica.bnf.fr answered 403 and
books.google.com 429 on 2026-12-23; aleph0.clarku.edu (Joyce) did not answer; archive.org `/download/` links redirect
to data nodes that fail, `/stream/<id>/<id>_djvu.txt` works.

## Statements, and where the library has them

`Books.lean` names are under `LeanBoard.FermatEra.Library`.

| Source (Heath's words, shortened) | Lean | Fidelity |
|---|---|---|
| Euclid VII.1–2: the greatest common measure, by repeated subtraction | `euclid_VII_2_reduce` | Ours divides out the measure; the existence of `Int.gcd` is taken as VII.2. |
| VII.23–29: properties of numbers prime to one another; VII.27: squares and cubes of coprime numbers are coprime | `euclid_VII_27` | Ours is for every power; Euclid stops at cubes, and the general case is the same argument (VII.24–26). |
| VII.30: "if any prime number measure the product, it will also measure one of the original numbers" | `euclid_VII_30` | Faithful. |
| VII.31: "any composite number is measured by some prime number", proved by descent | `euclid_VII_31` | Faithful. |
| IX.20: "prime numbers are more than any assigned multitude of prime numbers" | `euclid_IX_20` | Faithful. |
| IX.21–34: sums, differences and products of even and odd numbers | `even_or_odd`, and `Even`, `Odd` with their lemmas in the allowlist | The book has the rules; Lean's `% 2` and `Even`/`Odd` carry them. |
| Not stated in Euclid: coprime numbers whose product is a square are squares. It follows from IX.2 ("if two numbers by multiplying one another make a square number, they are similar plane numbers"), VIII.1 and the Porism to VIII.2 | `coprime_mul_eq_sq` | A consequence, not a proposition. We name no one who first stated it. |
| Euclid, Lemma 1 before X.29: "to find two square numbers such that their sum is also square"; Diophantus II.8–10 | `euclid_X_29_lemma` | Faithful (the construction). |
| Every primitive right triangle comes from two numbers (the converse) | `right_triangle_from_two_numbers` | **Not found as a statement before 1637.** Fermat uses it in Observation XLV. A reviewer should decide whether it may stay. |
| Descent: Observation XLV, "…non possunt dari infiniti in integris illo minores"; Euclid VII.31: "an infinite series of numbers … each of which is less than the other … is impossible in numbers" | `descent` | No pre-1637 text states the principle in general; Euclid uses it in VII.31. |
| Bézout's identity, `IsCoprime` (a·u + b·v = 1) | allowlist ERA part | **Not confirmed in a scan.** Usually credited to Bachet's 2nd ed. of 1624, which we did not find. |

## Fermat's own notes

- **Observation II**, on Diophantus II.8 (the margin note): Œuvres I, p. 291; p. 61 of the 1670 edition. "Cubum autem in duos cubos,
  aut quadratoquadratum in duos quadratoquadratos … Hanc marginis exiguitas non caperet."
- **Observation XLV**, on Bachet's commentary on VI.26 (Tannery's VI ends at VI.24): Œuvres I, pp. 340–341; pp. 338–339 of the 1670
  edition. "Area trianguli rectanguli in numeris non potest esse quadratus." This is the descent for the exponent 4, and
  `Calibration/Four.lean` follows it.

## Not confirmed

The Œuvres III page of the French translation of XLV; the pages of II.8 and VI.26 in Bachet 1621; Maurolico I.15 (the sum of the first
n odd numbers is n², proved from n to n + 1) was confirmed only from MacTutor, not from the scan.
