# Adversarial Audit: Helicity Conservation (`work/4097-heli`, `4df1fe3`)

- **Date:** 2026-12-27
- **Auditor:** Antigravity (`macuahuitl/lean-5`)
- **Commit audited:** `4df1fe38` (`origin/work/4097-heli`)
- **Files audited:**
  - `lean/LeanBoard/Drafts/Helicity.lean`
  - `lean/LeanBoard/Helicity/Calculus.lean`
  - `lean/LeanBoard/Helicity/Conserved.lean`
  - `lean/LeanBoard/Helicity/Test.lean`

## Verdict: **SOUND — ready for board integration** (zero fatal flaws; two small polish suggestions)

Every audited file has **zero `sorry`, zero custom `axiom`, zero `native_decide`**. The mathematical identities, curl sign convention, integrability guard, and endpoint one-sided derivatives all hold under inspection.

---

## 1. Statement Audit (`Drafts/Helicity.lean` & `Helicity/Conserved.lean`)

1. **`helicity_conserved`** (`Conserved.lean:142`):
   - Hypotheses: `hT : 0 < T`, `h : PeriodicSolutionOn (Icc 0 T) 0 u₀ v p`.
   - Conclusion: `∀ t ∈ Icc 0 T, ∫ x in {x | ∀ i, x i ∈ Ico 0 1}, ⟨v x t, curl (v · t) x⟩ = ∫ x in ..., ⟨v x 0, curl (v · 0) x⟩`.
   - Uses trusted `PeriodicSolutionOn` and `ClayNavierStokes.curl` with no hidden hypotheses. Docstring clearly states `"without friction (viscosity 0) and without outside force"`.
2. **`helicity_conserved_on` and `helicity_conserved_forever`** (`Conserved.lean:157-172`):
   - Clean extensions to any order-connected `J ⊆ Ici 0` containing `0` (including `[0, T)` and `[0, ∞)`), and directly to `NavierStokesExistenceAndSmoothnessPeriodic 0 u₀ 0 v p`.
   - Checked whether `helicity_conserved_on` secretly needs `UniqueDiffOn ℝ J`: it does **not** — at `t = 0` it closes by `rw [← h1]`, and for `0 < t` it restricts via `NSOn.mono` to `Icc 0 t`, where `uniqueDiffOn_Icc h1` holds unconditionally and `NSOn.shift` uses `DifferentiableWithinAt.hasDerivWithinAt` on `J`. Sound.
3. **`helicity_law`** (`Conserved.lean:100`):
   - States `HasDerivWithinAt (fun s => H(s)) (-2 * nu * ∫ x in box 3, ⟨curl (v · t) x, curl (curl (v · t)) x⟩) (Icc 0 T) t` for all `t ∈ Icc 0 T`.
   - **Sign & factor check:** Tested on the exact decaying Beltrami wave `v(x, t) = e^{-4π² ν t} (sin 2πz, σ cos 2πz, 0)` (`σ² = 1`): `curl v = 2πσ v`, `curl (curl v) = 4π² v = -Δ v`, `H(t) = 2πσ e^{-8π² ν t}`, so `H'(t) = -16π³ ν σ e^{-8π² ν t} = -2 ν ∫ ⟨2πσ v, 4π² v⟩`. Both the minus sign and factor of `2` are exact.
   - **Minor docstring polish:** `helicity_law`'s docstring says `"The law with friction"` without mentioning `"and without outside force"` (unlike `helicity_conserved`). Worth adding `"and without outside force"` for consistency with `BKM/Criterion.lean`.

---

## 2. Sign of `curl` and Vector Calculus Identities (`Helicity/Calculus.lean`)

- `Defs/Curl.lean` defines `curl u = (D₁ u₂ - D₂ u₁, D₂ u₀ - D₀ u₂, D₀ u₁ - D₁ u₀)` (standard right-hand rule, already verified in `research/lean/bkm-attack.md`).
- Checked every algebraic identity in `Helicity/Calculus.lean`:
  - `divergence_curl`: `∇ · (∇ × u) = 0` by Schwarz symmetry `D_comm`. Exact.
  - `curl_curl`: `∇ × (∇ × u) = -Δ u` for `∇ · u = 0`. Exact.
  - `integral_curl_inner`: `∫_{box 3} ⟨curl u, w⟩ = ∫_{box 3} ⟨u, curl w⟩` via exact divergence identity `⟨curl u, w⟩ - ⟨u, curl w⟩ = ∇ · (u × w)` integrated over `box 3` using `integral_box_fderiv` (periodicity). Checked component signs: `D₀(u₁ w₂ - u₂ w₁) + D₁(u₂ w₀ - u₀ w₂) + D₂(u₀ w₁ - u₁ w₀)` expands to `⟨curl u, w⟩ - ⟨u, curl w⟩` with zero sign errors.
  - `integral_adv_curl`: `∫_{box 3} ⟨(u · ∇) u, curl u⟩ = 0` via the Lamb identity `(u · ∇) u = ½ ∇(|u|²) - u × (∇ × u)` (so `⟨(u · ∇) u, curl u⟩ = ½ ⟨∇(|u|²), curl u⟩`), integrated against `divergence_curl` via `integral_box_pressure`. Exact — and notably does **not** require `div u = 0`.

---

## 3. Bochner Integral Default-Zero Trap

- **Guarded:** `helicity_integrable` explicitly proves `IntegrableOn (fun x => inner ℝ (v x t) (curl (v · t) x)) {x | ∀ i, x i ∈ Ico 0 1}` for every `t ∈ J` (`Conserved.lean:25`), using `integrableOn_box` on the continuous integrand. Thus the equality `H(t) = H(0)` cannot hold vacuously by Lean's convention that non-integrable integrals evaluate to `0`.
- **Dissipation integral in `helicity_law`:** Integrability of `⟨curl (v · t), curl (curl (v · t))⟩` is proved internally in `Conserved.lean` (`j1` + `eF`), though not exported as a separate public theorem. (Exporting a 3-line `helicity_dissipation_integrable` is optional, not blocking.)
- **Non-zero witnesses (`Helicity/Test.lean`):** `helicity_twist` proves `H(twist 1) = 2π` and `H(twist (-1)) = -2π`, and `volume_cell` proves `volume {x | ∀ i, x i ∈ Ico 0 1} = 1`, ruling out a degenerate cell measure or vanishing helicity.

---

## 4. One-Sided Derivatives at `t = 0` and `t = T` (`Helicity/Conserved.lean`)

- `hasDerivWithinAt_inner` (`Conserved.lean:59-97`) differentiates `s ↦ ∫_{box 3} ⟨f(·, s), g(·, s)⟩` within `Icc 0 T` at every `t ∈ Icc 0 T` (right derivative at `0`, left derivative at `T`, two-sided on `(0, T)`) by polarization `(|f+g|² - |f-g|²)/4` reducing to `NS3D.hasDerivWithinAt_energy_Icc`.
- In `helicity_law`, the symmetry step `half` (`Conserved.lean:116-122`) differentiates the identity `∫ ⟨v(t), curl v(s)⟩ = ∫ ⟨curl v(t), v(s)⟩` with respect to `s ∈ Icc 0 T` at `s = t`, using `(uniqueDiffOn_Icc hT t ht).eq_deriv`. Because `hT : 0 < T`, `UniqueDiffWithinAt ℝ (Icc 0 T) t` holds at both endpoints `0` and `T`, so one-sided derivatives match uniquely with no endpoint gap.
- `helicity_conserved` closes via `antitoneOn_of_hasDerivWithinAt_nonpos` and `monotoneOn_of_hasDerivWithinAt_nonneg` using `ContinuousWithinAt` on `Icc 0 T` and `HasDerivWithinAt` on `interior (Icc 0 T)`. Sound.

---

## 5. One Non-Fatal Test Gap (Recommended Upgrade)

- In `Helicity/Test.lean`, `fading nu σ` satisfies `adv (twist σ) (twist σ) = 0` (`adv_twist`, line 94) and `p = 0`. At `nu = 0`, `fading 0 1` is **steady** (`∂ₜ v = 0`, `(v · ∇) v = 0`, `∇ p = 0` all vanish identically).
- While `fading` nicely tests non-zero helicity (`±2π`), mirror sign-flip, and viscous decay (`not_conserved_with_friction`), **no test in `Helicity/Test.lean` exercises a time-dependent Euler (`ν = 0`) flow with non-zero transport `(v · ∇) v ≠ 0`**.
- **Simple upgrade (~25 LOC):** A Galilean-boosted Beltrami wave,
  `v(x, t) = e₂ + twist 1 (x - t • e₂)`, `p = 0`.
  Here `∂ₜ v = -∂₂(twist 1) ≠ 0`, `(v · ∇) v = +∂₂(twist 1) ≠ 0` (so a wrong sign on advection breaks the PDE), `curl v = 2π twist 1 (x - t • e₂)`, and `H(t) = 2π` is non-zero and conserved on a genuinely moving Euler flow!
