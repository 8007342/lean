# Fermat's margin, trial 3: report of the agent

Agent: Claude, 2026-12-26. Era library, allowlist and checker as they stood at the start; trials 1 and 2 imported, not edited;
nothing outside `lean/LeanBoard/FermatEra/Trial3/` and this folder was written. **16 era_check runs** (5 refused, 11 accepted, 5 of
those re-checks) and 14 `warm_check` compiles: 30 checks of the 40 allowed. Full record: `attempts.md`.

## What was proved (era_check accepted, no `sorry`)

| Target | Module | Main theorems | era_check (last run) |
|---|---|---|---|
| 1 | `Trial3.Form` | `divide`, `divide_again`, `choose_sign` (dividing `p² + 3q²` by a prime `c² + 3d²`), `not_dvd_small` | `ok: 334 constants, all allowed (108 of them plumbing, 4 from the library; 59 declarations of ours walked)` |
| 1 | `Trial3.Primes` | **`odd_prime_divisor_form`**: an odd prime measuring `p² + 3q²`, with `p`, `q` prime to one another, is `c² + 3d²` | `ok: 341 constants, all allowed (106 of them plumbing, 7 from the library; 84 declarations of ours walked)` |
| 1 | `Trial3.Cube` | **`eulerCube : EulerCube`**; **`flt_three : Trial.FLT 3`**, no hypothesis; `flt_of_three_dvd` (every exponent that 3 measures) | `ok: 400 constants, all allowed (127 of them plumbing, 8 from the library; 140 declarations of ours walked)` |
| 2 | `Trial3.SophieGermain` | **`sophie_germain`**: `p ≠ 2` prime, `2p + 1` prime, `p` measuring none of `x, y, z` ⟹ `xᵖ + yᵖ ≠ zᵖ` | `ok: 317 constants, all allowed (90 of them plumbing, 6 from the library; 38 declarations of ours walked)` |

Axioms of each main theorem: `propext`, `Classical.choice`, `Quot.sound`.

What each rests on in the library, over all three trials:

- `flt_three`: `descent`, `euclid_VII_1_division`, `euclid_VII_2_reduce`, `euclid_VII_30_e`, `euclid_VII_31_e`, `EPrime`,
  `even_or_odd`, `coprime_mul_eq_pow_odd`. **Neither of Fermat's two claims.**
- `sophie_germain`: `fermat_1640_little`, `euclid_VII_2_reduce`, `euclid_VII_2_measure`, `euclid_VII_30_e`, `EPrime`,
  `coprime_mul_eq_pow_odd`.

## Did the expectation hold?

Yes for the results, and one part turned out differently.

- **The exponent 3 closes with nothing assumed**, as expected. It was expected to rest on Fermat's two claims, and it does not
  need them. Their place is taken by a descent on the prime (`Primes.lean`). So this result does not depend on whether Fermat could
  prove his claims. Two things keep it from being "the books of 1637 alone": `coprime_mul_eq_pow_odd` is not a proposition of
  Euclid (the library says so), and `mul_pos` and `mul_nonneg` came onto the list only for this trial.
- **Sophie Germain's side conditions are gone**, as expected. This one does rest on Fermat's little theorem.
- **The general odd prime stays where it was**, as expected.

This says nothing about whether Fermat had such a proof. The proofs were written by a model that knows the later mathematics; what
is checked is which statements they use, not how one would have found them.

## What broke, and why

1. The first proof of Euler's lemma followed the README's plan (little theorem, then the claim of 1654). It compiled, and
   era_check refused it: `fermat_1654_square_and_triple` asks for `q % 3 = 1`, and the list has no fact about remainders by 3.
2. Bookkeeping: `omega` in `ℕ` leaves `Int.natCast_add/mul/nonneg`; `linarith` on a `≤` goal leaves `le_of_not_gt`.

## Target 3: what the general odd prime would need

Not proved, and nothing below was checked in Lean. With `S(x, y) = (xᵖ + yᵖ)/(x + y)`:

- **First case.** `abel_relations` gives `x + y = cᵖ` and `S(x, y) = γᵖ`. Germain ends it when `2p + 1` is prime (`sophie_germain`).
  For other `p` her method needs another auxiliary prime for each `p`, and no argument is known that finds one for every `p`.
- **Second case** (`p ∣ z`). First the relations would change: `x + y = pᵖᵐ⁻¹cᵖ`, `S(x, y) = p·γᵖ`. These look reachable with the
  present library, by the argument of `barlow`; they were not attempted. They do not give a smaller solution.
- **The missing statement**, in the role that `EulerCube` has for 3: *from `S(x, y) = γᵖ` (or `p·γᵖ`) with `x`, `y` prime to one
  another, `x + ζy` is a p-th power times a unit*, `ζ` a p-th root of 1. For 3 it can be said in whole numbers, because `S` is the
  form `p² + 3q²` and every odd prime measuring it has the same form; that is what `odd_prime_divisor_form` proves. For larger `p`,
  `S` has degree `p − 1`, and the statement rests on unique factorisation in ℤ[ζ] (Lamé's step, 1847), which fails for some `p`.
  Kummer's repair works for the regular primes and also needs his lemma on units for the second case.
- **The exponent 5** is the next one within reach of this method. The first case is done (`germain_five`). With `x = u + v`,
  `y = u − v`, `x⁵ + y⁵ = 2u((u² + 5v²)² − 5(2v²)²)`, so it needs the fifth-power lemma for `P² − 5Q²` (Dirichlet's step). Two parts
  of the present proof would have to be redone: the size estimate, since `P² − 5Q²` can be negative, and the units, which are
  infinite in number there.

## What the library or the list still lacks

- **Remainders by a number other than 2.** Either state `fermat_1654_square_and_triple` with `q = 3n + 1`, as Fermat worded it, or
  allow a remainder fact. As it stands, a checked proof can hardly use that statement for a general `q`.
- **The prefix `Mathlib.Meta.NormNum.` is wider than its comment says.** `Mathlib.Meta.NormNum.isInt_emod` is a general fact about
  remainders, for variables too, so applied by hand it would have passed the check. It was not used. The prefixes deserve a review.
- For the exponent 5: nothing known to be missing from the library; the work named above is a trial's own.

## Statements a human reviewer should read

`EulerCube` (`Trial2/Three.lean`), `Trial.FLT` (`Trial/Reduce.lean`), `flt_three`, `sophie_germain`, `odd_prime_divisor_form`, and
the library's `coprime_mul_eq_pow_odd`, `descent`, `EPrime` and `fermat_1640_little`, on which these results rest.
