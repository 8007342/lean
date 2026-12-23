import LeanBoard.Proofs.SchurFermat.Ramsey

/-!
Paper proof (Schur's colouring). Let `g` generate the cyclic group `(ZMod p)ˣ`. Write each nonzero
residue `d` as `g ^ e` and colour `d` by `e % n`: at most `n` colours, constant on each coset of the
`n`-th powers, since `g ^ e = g ^ (e % n) * (g ^ (e / n)) ^ n`. Colour the pair `x < y` of `0, …, p-1` by
the colour of `y - x`, which is between `1` and `p - 1`, so nonzero mod `p`. A monochromatic triangle
`x < y < z` gives `a = y - x`, `b = z - y`, `a + b = z - x`, all `g ^ r` times an `n`-th power `u ^ n`,
`v ^ n`, `w ^ n` of units; cancel `g ^ r`.
Mathlib: `IsCyclic.exists_monoid_generator`, `Submonoid.mem_powers_iff`, `ZMod.natCast_self_eq_zero`,
`ZMod.natCast_eq_zero_iff`, `Nat.div_add_mod`.
-/

namespace SchurFermat

theorem cast_ne_zero_of_lt {p d : ℕ} (h0 : 0 < d) (hd : d < p) : (d : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  exact absurd (Nat.le_of_dvd h0 h) (by omega)

theorem fermat_of_triangleRamsey {n N p : ℕ} [Fact p.Prime] (hn : 1 ≤ n)
    (hR : TriangleRamsey n N) (hp : N < p) :
    ∃ x y z : ZMod p, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ x ^ n + y ^ n = z ^ n := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := (ZMod p)ˣ)
  have hlog : ∀ u : (ZMod p)ˣ, ∃ e : ℕ, g ^ e = u := fun u => by
    obtain ⟨e, he⟩ := (Submonoid.mem_powers_iff _ _).1 (hg u)
    exact ⟨e, he⟩
  let lg : ℕ → ℕ := fun d =>
    if h : (d : ZMod p) ≠ 0 then Classical.choose (hlog (Units.mk0 _ h)) else 0
  have hlg : ∀ d : ℕ, (h : (d : ZMod p) ≠ 0) → ((g ^ lg d : (ZMod p)ˣ) : ZMod p) = d := by
    intro d h
    simp only [lg, dif_pos h]
    rw [Classical.choose_spec (hlog (Units.mk0 _ h))]
    rfl
  have hdec : ∀ d : ℕ, (d : ZMod p) ≠ 0 →
      (d : ZMod p) = ((g ^ (lg d % n) : (ZMod p)ˣ) : ZMod p) *
        ((g ^ (lg d / n) : (ZMod p)ˣ) : ZMod p) ^ n := by
    intro d h
    rw [← hlg d h, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← pow_mul, ← pow_add]
    congr 2
    have := Nat.mod_add_div (lg d) n
    linarith [mul_comm n (lg d / n)]
  obtain ⟨x, hx, y, hy, z, hz, hxy, hyz, h1, h2⟩ :=
    hR (Finset.range p) (Finset.range n) (fun x y => lg (y - x) % n) (by simp) (by simp; omega)
      (fun x _ y _ _ => by simp; exact Nat.mod_lt _ (by omega))
  simp only [Finset.mem_range] at hx hy hz
  have ha := cast_ne_zero_of_lt (p := p) (d := y - x) (by omega) (by omega)
  have hb := cast_ne_zero_of_lt (p := p) (d := z - y) (by omega) (by omega)
  have hc := cast_ne_zero_of_lt (p := p) (d := z - x) (by omega) (by omega)
  have hsum : ((y - x : ℕ) : ZMod p) + ((z - y : ℕ) : ZMod p) = ((z - x : ℕ) : ZMod p) := by
    rw [← Nat.cast_add]; congr 1; omega
  rw [hdec _ ha, hdec _ hb, hdec _ hc, ← h1, ← h2, ← mul_add] at hsum
  exact ⟨_, _, _, Units.ne_zero _, Units.ne_zero _, Units.ne_zero _,
    mul_left_cancel₀ (Units.ne_zero _) hsum⟩

end SchurFermat
