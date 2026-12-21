# Trial 3: LeanHammer with Lean's built-in selector

Status: approved by the coordinator with changes, 2026-12-21; the changes are included. Nothing in it has been run. Trial 3 is in `plan/mathlib-access.md`.

## The rule

Set by the coordinator before the list was made. `scripts/hammer_lemmas.lua` applies it, so nobody picks goals by hand:

1. **Lemma:** the last theorem of every lemma file of the four solved problems that were split into lemmas.
2. **Gap:** in the proof of that theorem, the first `have` whose value is a tactic block (`:= by`). None if there is no such `have`.

Disclosure: I had read most of these proofs before the script existed. The rule leaves no room for that to change the list.
`ExistsPrimeGe`, the example, has no lemma files and is left out.

## How each goal is run

Fixed on 2026-12-21, before any goal was run.

- **Name of the result:** "LeanHammer with Lean's built-in selector", everywhere. If it misses the mark, that says nothing
  about LeanHammer as shipped, which uses a trained model to choose premises.
- **Trial 3b,** only if the operator allows the downloads: LeanHammer as shipped, same goals, same mark, reported next to
  this one. It does not change the result of trial 3.
- **Order:** the proof check of `dev`, then the tactic list on all goals, then the hammer.
- **No network** for any run of the trial.
- **Same conditions for every tool:** 60 s per goal, the same imports, helpers removed. The tools are our tactic list
  (`AUTOMATIC` in `scripts/swarm.lua`), the hammer, and `grind +suggestions`: a plain Lean tactic that uses the same
  built-in selector, without the hammer. The pass mark concerns the hammer only.
- **The tactic list runs again on every goal,** `EvenDerangement4` included. Results from `swarm-1` are not reused: they
  came from another setup.
- **Out of reach:** the file with our proof, and every file that imports it. Only the listed imports stay. Theorems proved
  earlier in the same file are removed, and definitions the goal mentions stay. Results mark these goals, because they
  are harder than the originals.
- **Versions:** the hammer runs on Lean 4.37.0 and our files are for 4.37.1. A goal that does not compile on 4.37.0 is
  reported and left out, not rewritten.
- **Gaps are stated by Lean,** with `extract_goal`, once Mathlib is here. The hash of a gap covers its text, not its context.
- **Pass mark:** at least 3 goals that the hammer closes and the tactic list does not. A lemma and the gap from its own
  proof count at most once together, and so do the `key` gaps of the two K6 files.
- **What counts:** the text the hammer returns, compiled without the hammer on our Lean 4.37.1, with the three standard axioms.
  A "Try this" line alone is not a proof: the hammer also printed `grind => sorry` for goals it had not closed. Text that calls
  `duper` or `smt` needs the hammer's own libraries, so it does not count; those goals are reported separately.
- **Every goal is reported as one of:** closed, not closed, timed out, did not compile, tool error. A tool error is not a
  failure of the hammer.
- After each goal, we check that no premise selector's server is running. The built-in selector starts none.
- **Guard:** each hammer run starts with a small tactic that stops with `TOOL-ERROR` unless a built-in selector is registered
  and runs. See the tests below.

## Does the hammer build here? Yes (2026-12-21, memo)

- LeanHammer v4.37.0 (`3b13fb0`) built in 201 s as one build job, without Mathlib and without clang: the cvc5 binding came
  precompiled from its GitHub release. Peak memory was not measured; the job stayed under the 11.7 GiB ceiling.
- With the network cut off and no premises, it closed small goals through Duper and through cvc5 (`smt`). With
  `disableSmt := true` it runs without cvc5, but cvc5 is still a dependency of the build.
- Use `lake lean File.lean`. Under `lake env lean`, `smt` crashed because the native library was not loaded.
- The shipped premise selector has not run. It needs three downloads, which wait for the operator:

| File | Size | Source | Licence |
|---|---|---|---|
| `mathlib.db` (v4.37.0) | 925 MB | GitHub, chasenorman/PremiseSelection | repository: MIT; none stated for the file itself |
| `premise-selector-v4.36.0.gguf` | 166 MB | Hugging Face, chasenorman | **none stated**, and no model card |
| `llama-premise-v15-bin-ubuntu-vulkan-x64.tar.gz` | 30 MB | GitHub, FrederickPu/llama.cpp, a modified llama.cpp, prebuilt | MIT |

It starts a server on 127.0.0.1 that keeps running after Lean exits, so trial 3b has to stop it after each goal. Its code calls
`lsof`, which this forge does not have.

### Lean's built-in selector: how, and what the tests showed

The hammer asks whichever premise selector was registered last. This line, after `import Hammer`, registers Lean's default:

    set_library_suggestions open Lean.LibrarySuggestions in sineQuaNonSelector.filterGrindAnnotated.intersperse currentFile

It uses no model and starts no server: it ranks theorems by the names they share with the goal. Tested on 2026-12-21 on tiny
goals that are not in the list, without network and without Mathlib:

| Test | Outcome |
|---|---|
| Built-in selector | Works. It closed associativity of `Nat.gcd` with `apply Nat.gcd_assoc`, a premise it found |
| Line broken on purpose, no guard | Lean reports the broken line but still registers a selector that cannot run. The hammer then turned to the shipped one and stopped at a missing program, `lsof`; the download it leads to was not reached |
| Line broken, or left out, with the guard | `TOOL-ERROR` before the hammer starts |
| No premises at all | Two of three goals still closed, by `grind` alone |
| `a ∣ b`, `b ∣ a`, so `a = b` in `Nat` | Not closed, with or without premises |

- So checking that some selector is registered is not enough; the guard also checks that it runs.
- For the goal `b ∣ a`, `0 < a`, so `b ≤ a` in `Nat`, all 100 suggestions had the same score and came in alphabetical order:
  98 were about `Int`, and `Nat.le_of_dvd`, which closes the goal, was not among them. Expect this selector to be weak on
  goals with common names. We do not tune it for the trial.
- `currentFile` offers theorems of the same file, which is one more reason to remove the helpers.

## The list

Hashes are the first 12 digits of the SHA-256 of the statement with whitespace collapsed. "Helpers" counts the theorems
proved before the planned one in the same file. Made by `lua scripts/hammer_lemmas.lua` at `8b8a429`.

59 goals: 33 planned lemmas and 26 gaps.

### Needs no earlier lemma of ours

| File | Kind | Name | Statement hash | Lines of our proof | Helpers in the file | Project imports |
|---|---|---|---|---|---|---|
| `Erdos1084EasyUpperD2/CountByOrientation` | lemma | `unitDistNum_le_sum` | `678cc6a8dd78` | 16 | 0 | `Defs.Erdos1084` |
| `Erdos1084EasyUpperD2/DistOfInner` | lemma | `dist_lt_one_of_inner` | `6548556ae0bb` | 9 | 0 | `Defs.Erdos1084` |
| `Erdos1084EasyUpperD2/DistOfInner` | gap | `hq2` | `077ed3687c20` | 2 | 0 | `Defs.Erdos1084` |
| `Erdos1084EasyUpperD2/ExistsTop` | lemma | `exists_top` | `5ff4e471df9b` | 8 | 0 | `Defs.Erdos1084` |
| `Erdos1084EasyUpperD2/ExistsTop` | gap | `hlt` | `dc46b83163e7` | 3 | 0 | `Defs.Erdos1084` |
| `Erdos1084EasyUpperD2/FLe` | lemma | `f_le_of_forall` | `df2ed98b5de1` | 8 | 0 | `Defs.Erdos1084` |
| `Erdos1084EasyUpperD2/SectorInner` | lemma | `sector_inner` | `25e1c07fab13` | 43 | 2 | `Defs.Erdos1084` |
| `Erdos1084EasyUpperD2/SectorInner` | gap | `hb` | `e87f69d6c88f` | 1 | 2 | `Defs.Erdos1084` |
| `Erdos269Infinite/Enum` | lemma | `a_enum` | `cc7426a959ef` | 11 | 0 | `Defs.Erdos269` |
| `Erdos269Infinite/Enum` | gap | `hinf` | `fea966d437ec` | 6 | 0 | `Defs.Erdos269` |
| `Erdos269Infinite/IrrationalCriterion` | lemma | `irrational_of_small_tails` | `d8e86888c834` | 47 | 0 | `Defs.Erdos269` |
| `Erdos269Infinite/IrrationalCriterion` | gap | `hB` | `32572918f745` | 1 | 0 | `Defs.Erdos269` |
| `Erdos269Infinite/LacunarySummable` | lemma | `summable_of_lacunary` | `afcb32c3f567` | 58 | 0 | `Defs.Erdos269` |
| `Erdos269Infinite/LacunarySummable` | gap | `hlacQ` | `bfce31669fe3` | 2 | 0 | `Defs.Erdos269` |
| `Erdos269Infinite/SmallProduct` | lemma | `exists_small_product` | `4d3142397013` | 52 | 0 | `Defs.Erdos269` |
| `Erdos269Infinite/SmallProduct` | gap | `hns` | `5b5d05d2001d` | 21 | 0 | `Defs.Erdos269` |
| `Erdos269Infinite/SmoothCount` | lemma | `smooth_count_le` | `76e09403e2ec` | 36 | 0 | `Defs.Erdos269` |
| `Erdos269Infinite/SmoothCount` | gap | `hQpos` | `eb9a601cb830` | 1 | 0 | `Defs.Erdos269` |
| `Erdos269Infinite/SumInvSq` | lemma | `sum_inv_sq_le` | `3ec2176cb151` | 19 | 0 | `Defs.Erdos269` |
| `Erdos269Infinite/SumInvSq` | gap | `hsub` | `e6bd7e2b52e6` | 5 | 0 | `Defs.Erdos269` |
| `Erdos835Known/Checker` | lemma | `refute_sound` | `d35bfaa3461f` | 6 | 12 | `Proofs.Erdos835Known.Basic` |
| `Erdos835Known/Divisibility` | lemma | `IsDesign.dvd_choose` | `799a6aad68a5` | 62 | 0 | `Proofs.Erdos835Known.Basic` |
| `Erdos835Known/Divisibility` | gap | `hT` | `59ea3d59f475` | 2 | 0 | `Proofs.Erdos835Known.Basic` |
| `Erdos835Known/EvenDerangement4` | lemma | `evenDerangement4` | `2ce346640e89` | 2 | 0 | none |
| `Erdos835Known/EvenDerangement6` | lemma | `evenDerangement6` | `07b3300878c9` | 40 | 1 | none |
| `Erdos835Known/EvenDerangement6` | gap | `c₁` | `f5357e485d88` | 1 | 1 | none |
| `Erdos835Known/ExactCover` | lemma | `exists_isLarge` | `72403803bf35` | 39 | 0 | `Proofs.Erdos835Known.Basic` |
| `Erdos835Known/ExactCover` | gap | `hinter` | `bf464731e54f` | 13 | 0 | `Proofs.Erdos835Known.Basic` |
| `Erdos835Known/ExchangePerm` | lemma | `IsDesign.exists_perm` | `a135a127dce6` | 78 | 0 | `Proofs.Erdos835Known.Basic` |
| `Erdos835Known/ExchangePerm` | gap | `hcard` | `43ef000c4bc5` | 1 | 0 | `Proofs.Erdos835Known.Basic` |
| `Erdos835Known/Relabel` | lemma | `IsLarge.relabel` | `185a2eb93fc3` | 32 | 0 | `Proofs.Erdos835Known.Basic` |
| `Erdos835Known/Relabel` | gap | `hl` | `1725cc820278` | 2 | 0 | `Proofs.Erdos835Known.Basic` |
| `Erdos889V0Gt1/Bridge` | lemma | `one_lt_v₀_of_two_primes` | `a7cdeb1d0c24` | 9 | 0 | `Defs.Erdos889` |
| `Erdos889V0Gt1/Bridge` | gap | `key` | `7d8e9cfe72f7` | 5 | 0 | `Defs.Erdos889` |
| `Erdos889V0Gt1/EvenExponent` | lemma | `exists_two_primes_dvd_two_pow_even_sub_one` | `dc43d106e0ab` | 13 | 0 | `Defs.Erdos889` |
| `Erdos889V0Gt1/EvenExponent` | gap | `hf` | `f02270813e9b` | 1 | 0 | `Defs.Erdos889` |
| `Erdos889V0Gt1/NeThreePow` | lemma | `two_pow_add_one_ne_three_pow` | `463183524a96` | 15 | 0 | `Defs.Erdos889` |
| `Erdos889V0Gt1/NeThreePow` | gap | `hc` | `05d5499414d9` | 2 | 0 | `Defs.Erdos889` |
| `Erdos889V0Gt1/Split` | lemma | `eq_two_pow_or_two_primes_of_even` | `65b1e5637849` | 3 | 0 | `Defs.Erdos889` |

### Imports an earlier proof file of ours

| File | Kind | Name | Statement hash | Lines of our proof | Helpers in the file | Project imports |
|---|---|---|---|---|---|---|
| `Erdos269Infinite/FactorizationLcm` | lemma | `factorization_partialLcm` | `ac5ae43cdaf4` | 38 | 1 | `Defs.Erdos269`, `Proofs.Erdos269Infinite.Enum`, `Proofs.Erdos269Infinite.PartialLcm` |
| `Erdos269Infinite/FactorizationLcm` | gap | `hin` | `ed2ff2864850` | 2 | 1 | `Defs.Erdos269`, `Proofs.Erdos269Infinite.Enum`, `Proofs.Erdos269Infinite.PartialLcm` |
| `Erdos269Infinite/GoodPrime` | lemma | `exists_good_prime` | `19f54c41b3f6` | 53 | 0 | `Defs.Erdos269`, `Proofs.Erdos269Infinite.LacunarySummable`, `Proofs.Erdos269Infinite.SmoothCount`, `Proofs.Erdos269Infinite.SmallProduct` |
| `Erdos269Infinite/GoodPrime` | gap | `hlac` | `06d226118647` | 10 | 0 | `Defs.Erdos269`, `Proofs.Erdos269Infinite.LacunarySummable`, `Proofs.Erdos269Infinite.SmoothCount`, `Proofs.Erdos269Infinite.SmallProduct` |
| `Erdos269Infinite/PartialLcm` | lemma | `partialLcm_pos_and_dvd` | `184ef0ca0cab` | 12 | 0 | `Defs.Erdos269`, `Proofs.Erdos269Infinite.Enum` |
| `Erdos269Infinite/SummableLcm` | lemma | `summable_partialLcm` | `f747b909ed29` | 42 | 0 | `Defs.Erdos269`, `Proofs.Erdos269Infinite.Enum`, `Proofs.Erdos269Infinite.PartialLcm`, `Proofs.Erdos269Infinite.TailLcmTwo` |
| `Erdos269Infinite/SummableLcm` | gap | `hbound` | `3f78c4ca9bdf` | 22 | 0 | `Defs.Erdos269`, `Proofs.Erdos269Infinite.Enum`, `Proofs.Erdos269Infinite.PartialLcm`, `Proofs.Erdos269Infinite.TailLcmTwo` |
| `Erdos269Infinite/TailBound` | lemma | `tail_bound` | `16719759b4c6` | 53 | 0 | `Defs.Erdos269`, `Proofs.Erdos269Infinite.SumInvSq` |
| `Erdos269Infinite/TailBound` | gap | `hp'` | `f29daf1e2041` | 1 | 0 | `Defs.Erdos269`, `Proofs.Erdos269Infinite.SumInvSq` |
| `Erdos269Infinite/TailLcmOne` | lemma | `tail_lcm_one` | `70b800bdc45f` | 47 | 0 | `Defs.Erdos269`, `Proofs.Erdos269Infinite.Enum`, `Proofs.Erdos269Infinite.PartialLcm`, `Proofs.Erdos269Infinite.FactorizationLcm` |
| `Erdos269Infinite/TailLcmOne` | gap | `hnd` | `8ec18b3bf1cd` | 15 | 0 | `Defs.Erdos269`, `Proofs.Erdos269Infinite.Enum`, `Proofs.Erdos269Infinite.PartialLcm`, `Proofs.Erdos269Infinite.FactorizationLcm` |
| `Erdos269Infinite/TailLcmTwo` | lemma | `tail_lcm_two` | `ced1c20b03cf` | 57 | 0 | `Defs.Erdos269`, `Proofs.Erdos269Infinite.Enum`, `Proofs.Erdos269Infinite.PartialLcm`, `Proofs.Erdos269Infinite.FactorizationLcm` |
| `Erdos269Infinite/TailLcmTwo` | gap | `hD0` | `765fc7cec6e8` | 3 | 0 | `Defs.Erdos269`, `Proofs.Erdos269Infinite.Enum`, `Proofs.Erdos269Infinite.PartialLcm`, `Proofs.Erdos269Infinite.FactorizationLcm` |
| `Erdos835Known/CoreK4` | lemma | `no_type22` | `b89ccdaff0b4` | 12 | 1 | `Proofs.Erdos835Known.Checker` |
| `Erdos835Known/CoreK4` | gap | `key` | `0e005d3f43d5` | 1 | 1 | `Proofs.Erdos835Known.Checker` |
| `Erdos835Known/CoreK6Type33` | lemma | `no_type33` | `367005c503ab` | 12 | 1 | `Proofs.Erdos835Known.Checker` |
| `Erdos835Known/CoreK6Type33` | gap | `key` | `26e86b966eca` | 1 | 1 | `Proofs.Erdos835Known.Checker` |
| `Erdos835Known/CoreK6Type42` | lemma | `no_type42` | `20adfac42249` | 12 | 1 | `Proofs.Erdos835Known.Checker` |
| `Erdos835Known/CoreK6Type42` | gap | `key` | `26e86b966eca` | 1 | 1 | `Proofs.Erdos835Known.Checker` |
| `Erdos889V0Gt1/OtherPrime` | lemma | `exists_prime_dvd_two_pow_add_one` | `2b19f9169232` | 6 | 0 | `Proofs.Erdos889V0Gt1.NeThreePow` |
