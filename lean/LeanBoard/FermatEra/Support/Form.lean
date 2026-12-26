import Mathlib

/-!
# Proof behind one library statement: primes 3n + 1 are a square and the triple of a square

Fermat claimed it to Pascal (25 September 1654); Euler proved it (published 1763). The library states it
(`Library/Books.lean`, `fermat_1654_square_and_triple`); this file only holds the proof, with any of Mathlib.
-/

namespace LeanBoard.FermatEra.Support

/-- For a prime `q = 3n + 1`, `-3` is a square modulo `q`. -/
theorem exists_sq_eq_neg_three {q : ℕ} (hq : q.Prime) (h1 : q % 3 = 1) : ∃ r : ZMod q, r ^ 2 = -3 := by
  haveI : Fact q.Prime := ⟨hq⟩
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hc : 3 ∣ Fintype.card (ZMod q)ˣ := by
    rw [ZMod.card_units]
    omega
  obtain ⟨w, hw⟩ := exists_prime_orderOf_dvd_card 3 hc
  have h3 : (w : ZMod q) ^ 3 = 1 := by
    have h := pow_orderOf_eq_one w
    rw [hw] at h
    rw [← Units.val_pow_eq_pow_val, h, Units.val_one]
  have hne : (w : ZMod q) - 1 ≠ 0 := by
    intro h
    have hw1 : w = 1 := Units.ext (by simpa using sub_eq_zero.1 h)
    rw [hw1, orderOf_one] at hw
    omega
  have hs : (w : ZMod q) ^ 2 + w + 1 = 0 := by
    apply (mul_eq_zero.1 (_ : ((w : ZMod q) - 1) * ((w : ZMod q) ^ 2 + w + 1) = 0)).resolve_left hne
    linear_combination h3
  exact ⟨2 * w + 1, by linear_combination 4 * hs⟩

/-- Thue's lemma: a line through the origin modulo `q` has a small nonzero point. -/
theorem exists_small {q : ℕ} (hq : q.Prime) (r : ZMod q) :
    ∃ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) ∧ x ^ 2 < q ∧ y ^ 2 < q ∧ (x : ZMod q) = r * y := by
  haveI : Fact q.Prime := ⟨hq⟩
  have hlt : q.sqrt * q.sqrt < q := by
    refine lt_of_le_of_ne (Nat.sqrt_le q) fun h => ?_
    exact hq.prime.irreducible.not_isSquare ⟨q.sqrt, h.symm⟩
  have hcard : Fintype.card (ZMod q) < Fintype.card (Fin (q.sqrt + 1) × Fin (q.sqrt + 1)) := by
    simpa [ZMod.card] using Nat.lt_succ_sqrt q
  obtain ⟨⟨u, v⟩, ⟨u', v'⟩, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun p : Fin (q.sqrt + 1) × Fin (q.sqrt + 1) => ((p.1 : ℕ) : ZMod q) - r * ((p.2 : ℕ) : ZMod q)) hcard
  have small : ∀ a b : Fin (q.sqrt + 1), (((a : ℕ) : ℤ) - ((b : ℕ) : ℤ)) ^ 2 < q := by
    intro a b
    have ha := a.is_lt
    have hb := b.is_lt
    have hz : ((q.sqrt : ℕ) : ℤ) * (q.sqrt : ℕ) < q := by exact_mod_cast hlt
    have h2 : (((a : ℕ) : ℤ) - ((b : ℕ) : ℤ)) ^ 2 ≤ ((q.sqrt : ℕ) : ℤ) ^ 2 :=
      sq_le_sq' (by omega) (by omega)
    linarith [sq ((q.sqrt : ℕ) : ℤ)]
  refine ⟨((u : ℕ) : ℤ) - ((u' : ℕ) : ℤ), ((v : ℕ) : ℤ) - ((v' : ℕ) : ℤ), ?_, small u u', small v v', ?_⟩
  · by_contra h
    push Not at h
    exact hne (Prod.ext (Fin.ext (by simpa using (by omega : (u : ℕ) = u')))
      (Fin.ext (by simpa using (by omega : (v : ℕ) = v'))))
  · push_cast
    linear_combination heq

/-- A prime `q` that leaves 1 when divided by 3 is `c² + 3d²`. -/
theorem prime_eq_sq_add_three_sq {q : ℕ} (hq : q.Prime) (h1 : q % 3 = 1) :
    ∃ c d : ℤ, (q : ℤ) = c ^ 2 + 3 * d ^ 2 := by
  have hq2 : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with h | h
    · subst h
      omega
    · exact h
  obtain ⟨r, hr⟩ := exists_sq_eq_neg_three hq h1
  obtain ⟨x, y, hne, hx, hy, hxy⟩ := exists_small hq r
  have hd : (q : ℤ) ∣ x ^ 2 + 3 * y ^ 2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hxy]
    linear_combination (y : ZMod q) ^ 2 * hr
  have hpos : 0 < x ^ 2 + 3 * y ^ 2 := by
    rcases hne with h | h <;> positivity
  obtain ⟨k, hk⟩ := hd
  have hq0 : (0 : ℤ) < q := by exact_mod_cast hq.pos
  have hk0 : 0 < k := by
    rw [hk] at hpos
    exact pos_of_mul_pos_right hpos hq0.le
  have hk4 : k < 4 := by nlinarith
  interval_cases k
  · exact ⟨x, y, by linarith⟩
  · exfalso
    obtain ⟨a, ha | ha⟩ := Int.even_or_odd' x <;> obtain ⟨b, hb | hb⟩ := Int.even_or_odd' y <;>
      subst ha hb <;> ring_nf at hk <;> omega
  · have h3 : (3 : ℤ) ∣ x := Int.prime_three.dvd_of_dvd_pow (n := 2) ⟨q - y ^ 2, by linarith⟩
    obtain ⟨z, rfl⟩ := h3
    exact ⟨y, z, by linarith⟩

end LeanBoard.FermatEra.Support
