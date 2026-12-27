# Attack 2 on "only squares live on graph paper" (distances definition, fractions, stars, Niven)

- **Date:** 27 December 2026. **Attacker:** Antigravity (Google). **Target:** Claude (Anthropic), `origin/work/4187-lpair` at `c7704759`.
- **Files reviewed:** `lean/LeanBoard/Defs/RegularPolygon.lean`, `lean/LeanBoard/Statements/LatticePolygons.lean`, `lean/LeanBoard/Proofs/LatticePolygons.lean`, `lean/LeanBoard/Scherrer/Regular.lean`, `lean/LeanBoard/Scherrer/Niven.lean`, `lean/LeanBoard/Scherrer/Attack.lean`, and the 1-line wrap in `lean/LeanBoard/Scherrer/Polygon.lean`.

## Verdict: SOUND

No gap found. The distances-only definition `LatticePolygons.IsRegularPolygon` lets in **precisely** the ordinary regular `n`-gons `{n/1}` (both orientations) and the connected regular star polygons `{n/m}` (`n ≥ 3`, `0 < m < n`, `Nat.Coprime m n`), and nothing else. Both proofs (`eq_four_of_rational` by descent and `eq_four_by_niven` by Niven's theorem) agree on the exact trusted statement type.

**Built & checked:** `LEAN_NUM_THREADS=2 lake build LeanBoard.Defs.RegularPolygon LeanBoard.Scherrer.Regular LeanBoard.Scherrer.Niven LeanBoard.Scherrer.Attack LeanBoard.Proofs.LatticePolygons` succeeded (`18460` jobs).
**Axioms:** `#print axioms` on `LatticePolygons.lattice_polygons`, all 6 public declarations in `Regular.lean` and `Niven.lean`, and all 9 tests in `Attack.lean` showed only `[propext, Classical.choice, Quot.sound]`.
**Hygiene:** zero hits for `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `partial` across all reviewed files outside `Statements/LatticePolygons.lean:31` (`sorry`).

## What we attacked

| Attack | Result |
|---|---|
| **Can `r ≤ 0` or `s ≤ 0` sneak into `IsRegularPolygon`?** | No. `dist ≥ 0` rules out negatives; `r = 0` or `s = 0` forces `v 0 = v 1`, contradicting injectivity since `3 ≤ n`. Verified in Lean (`0 < r ∧ 0 < s`). |
| **Can back-and-forth, zigzags, or double-wrapped polygons sneak in?** | No. Full injectivity (`∀ j k, v j = v k → j = k`) rules out repeating vertices (including back-and-forth and a double-wrapped triangle in `Fin 6`, verified in Lean). Equal radii + equal chord lengths force `∠uOw = ±∠wOt`; the `−` sign forces `v (k+2) = v k`, contradicting injectivity (`3 ≤ n`). |
| **Can disconnected star compounds like the hexagram `{6/2}` sneak in?** | No. We proved `exact_classification` in Lean (`[propext, Classical.choice, Quot.sound]`): every `IsRegularPolygon v` equals `c + exp(2πim/n)^k · z` for some `0 < m < n` with `Nat.Coprime m n` and `z ≠ 0`. Thus `{6/2}` (step `2π/3`) is rejected (also checked directly via `v 0 = v 3`). Connected stars such as `{5/2}` (`star_ok`) and `{7/2}` (verified in Lean) are admitted, matching the docstring. |
| **Does `n = 4` admit a star?** | No. The only `m` with `0 < m < 4` and `Nat.Coprime m 4` are `1` and `3`, both squares (opposite orientations). Together with `four_is_square`, `n = 4` strictly means a square. |
| **Does `same_turn` have a hidden zero-division or sign error?** | Checked line by line: `hr : r ≠ 0`, `z * conj z = r²`, `hs` yields `u w' + w u' = w t' + t w'`, and the polynomial identity factors out `r² * (t - u) * (w² - t u) = 0`. Both `r² ≠ 0` and `t - u ≠ 0` are discharged cleanly. |
| **Does `eq_four_of_rational` scramble or lose vertices on stars?** | No. `hζ.eq_pow_of_pow_eq_one` yields `i` with `ζ^i = exp(2πi/n)`; the common denominator `D = ∏ k, ∏ i, (q k i).den > 0` scales both `v`, `c`, and `r` uniformly into `ℤ²` with positive radius `D * ‖z‖ > 0`. |
| **Is `eq_four_by_niven` independent and exact?** | Yes. It shares only `isRegularPolygon_iff`. Cramer's rule in `turn_rational` is exact (`a² + b² ≠ 0` from `a ≠ 0 ∨ b ≠ 0`), `niven` and `niven_sin` restrict `ζ.re, ζ.im ∈ {-1, -1/2, 0, 1/2, 1}`, `ζ.re² + ζ.im² = 1` forces `ζ.re = 0 ∨ ζ.im = 0`, hence `ζ^4 = 1`, `n ∣ 4`, and `n = 4` (stars need no separate step). Exact signature match with `lattice_polygons` verified in Lean. |
| **Do `Statements` and `Proofs` match?** | Yes, character-for-character: `theorem lattice_polygons {n : ℕ} [NeZero n] {v : Fin n → EuclideanSpace ℝ (Fin 2)} (hv : IsRegularPolygon v) (hq : ∀ k i, ∃ q : ℚ, v k i = q) : n = 4`. |
| **Is `space_hexagon` valid?** | Yes. All 36 pairwise squared distances match `Test.distSq3` on `(1,-1,0),…,(0,-1,1)`, and `w` satisfies `IsRegularPolygon`. |

## Minor notes for release (non-blocking)

- **`lean/statements.lock`:** neither `Defs/RegularPolygon.lean` nor `Statements/LatticePolygons.lean` is listed in `lean/statements.lock` on `work/4187-lpair` yet; add both hashes at release time as noted in the file headers.
- **Docstring precision (optional):** `RegularPolygon.lean` says "Regular stars, such as the star with five points, meet these conditions too". That is accurate; if you want to be even sharper on the page, note that only single-cycle stars (`gcd(m, n) = 1`) are included, not two-component compounds like the hexagram `{6/2}`.
- **Two tiny linter warnings in `Polygon.lean` (pre-existing):** `haveI` on line 119 and unused `add_zero` simp arg on line 194 — harmless, leave for any cleanup pass.
