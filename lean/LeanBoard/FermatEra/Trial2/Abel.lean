import LeanBoard.FermatEra.Trial2.Germain

/-!
# Trial 2, target 2: Abel's relations in the first case, for every odd prime

Barlow (1810) and Abel (1823, letter to Holmboe): if `xᵖ + yᵖ = zᵖ` with `x`, `y` prime to one another and the prime
`p` measuring none of `x, y, z`, then `x + y = cᵖ`, `z − x = aᵖ`, `z − y = bᵖ` (and the cofactors are p-th powers too).

Also here: a number not measured by Euclid's prime `p` is prime to `p` (`cop_of_eprime`, from Euclid VII.2 and VII
def. 11), so Sophie Germain's theorem holds for every pair of primes `p`, `2p + 1` **given Fermat's little theorem
for `2p + 1`** (`germain_of_little`), which the library does not have.
-/

namespace LeanBoard.FermatEra.Trial2

open LeanBoard.FermatEra.Library

/-- A number not measured by a prime `p` (Euclid VII def. 11) is prime to it: their greatest common measure measures
`p`, so it is `1` or `p` (VII.2). -/
theorem cop_of_eprime {p : ℕ} (hp : Library.EPrime p) (a : ℤ) (h : ¬ (p : ℤ) ∣ a) : IsCoprime a (p : ℤ) := by
  have ha0 : a ≠ 0 := by
    intro e
    exact h ⟨0, by rw [e]; ring⟩
  obtain ⟨g, a', P', hg, hgcd, ha, hP⟩ := euclid_VII_2_measure (b := (p : ℤ)) ha0
  have hpg : p = Int.natAbs P' * g := by
    rw [← Int.natAbs_natCast p, hP, Int.natAbs_mul, Int.natAbs_natCast]
  rcases hp.2 g ⟨Int.natAbs P', by rw [hpg]; ring⟩ with rfl | rfl
  · obtain ⟨u, v, huv⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hgcd
    refine ⟨u, v, ?_⟩
    rw [ha, hP]
    exact (show u * (a' * 1) + v * (P' * 1) = 1 by linear_combination huv)
  · exact absurd ⟨a', by rw [ha]; ring⟩ h

/-- The exponent `2k + 1` counted in `ℤ` is the cast of the one in `ℕ`. -/
theorem oddCount_cast (k : ℕ) : Trial.oddCount k = ((2 * k + 1 : ℕ) : ℤ) := by
  induction k using Nat.rec with
  | zero => rfl
  | succ k ih =>
    show Trial.oddCount k + 2 = ((2 * (k + 1) + 1 : ℕ) : ℤ)
    rw [ih]
    rfl

/-- A number not measured by the prime `2k + 1` is prime to `oddCount k`. -/
theorem cop_oddCount {k : ℕ} (hp : Library.EPrime (2 * k + 1)) (a : ℤ) (h : ¬ Trial.oddCount k ∣ a) :
    IsCoprime a (Trial.oddCount k) := by
  rw [oddCount_cast] at h ⊢
  exact cop_of_eprime hp a h

/-- **Abel's relations** (first case): `x + y = cᵖ`, `z − x = aᵖ`, `z − y = bᵖ`, and `S(x, y) = γᵖ`, for a prime
`p = 2k + 1` measuring none of `x, y, z` and `x`, `y` prime to one another. -/
theorem abel_relations {k : ℕ} (hp : Library.EPrime (2 * k + 1)) {x y z : ℤ} (hxy : Int.gcd x y = 1)
    (hx : ¬ ((2 * k + 1 : ℕ) : ℤ) ∣ x) (hy : ¬ ((2 * k + 1 : ℕ) : ℤ) ∣ y) (hz : ¬ ((2 * k + 1 : ℕ) : ℤ) ∣ z)
    (h : x ^ (2 * k + 1) + y ^ (2 * k + 1) = z ^ (2 * k + 1)) :
    (∃ c, x + y = c ^ (2 * k + 1)) ∧ (∃ a, z - x = a ^ (2 * k + 1)) ∧ (∃ b, z - y = b ^ (2 * k + 1)) ∧
      ∃ γ, Trial.oddSum x y k = γ ^ (2 * k + 1) := by
  have heq : x ^ (2 * k + 1) + y ^ (2 * k + 1) + (-z) ^ (2 * k + 1) = 0 := by
    rw [odd_neg_pow]
    linear_combination h
  have heq2 : y ^ (2 * k + 1) + (-z) ^ (2 * k + 1) + x ^ (2 * k + 1) = 0 := by linear_combination heq
  have heq3 : (-z) ^ (2 * k + 1) + x ^ (2 * k + 1) + y ^ (2 * k + 1) = 0 := by linear_combination heq
  have cxy : IsCoprime x y := Int.isCoprime_iff_gcd_eq_one.mpr hxy
  have cyz : IsCoprime y (-z) := cop_third (2 * k) cxy heq
  have czx : IsCoprime (-z) x := cop_third (2 * k) cyz heq2
  have hz' : ¬ ((2 * k + 1 : ℕ) : ℤ) ∣ -z := by
    rintro ⟨d, hd⟩
    exact hz ⟨-d, by linear_combination -hd⟩
  have px := cop_of_eprime hp x hx
  have py := cop_of_eprime hp y hy
  have pz := cop_of_eprime hp (-z) hz'
  rw [← oddCount_cast] at px py pz
  obtain ⟨⟨c, hc⟩, ⟨γ, hγ⟩⟩ := barlow k cxy pz heq
  obtain ⟨⟨A, hA⟩, -⟩ := barlow k cyz px heq2
  obtain ⟨⟨B, hB⟩, -⟩ := barlow k czx py heq3
  refine ⟨⟨c, hc⟩, ⟨-B, ?_⟩, ⟨-A, ?_⟩, ⟨γ, hγ⟩⟩
  · rw [odd_neg_pow]
    linear_combination -hB
  · rw [odd_neg_pow]
    linear_combination -hA

/-- With Euclid's prime `q`, Fermat's little theorem at `q = 2p + 1` gives the remainders of p-th powers: `a^(2p) − 1 =
(aᵖ − 1)(aᵖ + 1)`, and `q` measures one factor (Euclid VII.30). -/
theorem powRes_of_little {p q : ℕ} (hq : Library.EPrime q)
    (hlittle : ∀ a : ℤ, (q : ℤ) ∣ a ∨ (q : ℤ) ∣ a ^ (2 * p) - 1) : PowRes (q : ℤ) p := by
  intro a
  rcases hlittle a with h0 | h1
  · exact Or.inl h0
  · rw [show a ^ (2 * p) - 1 = (a ^ p - 1) * (a ^ p + 1) by ring] at h1
    rcases euclid_VII_30_e hq h1 with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact Or.inr ⟨t, 1, Or.inl rfl, by linear_combination ht⟩
    · exact Or.inr ⟨t, -1, Or.inr rfl, by linear_combination ht⟩

/-- **Sophie Germain's theorem, first case, for every prime `p = 2k + 1`**, given Fermat's little theorem for the
auxiliary prime `q` and that `q` measures none of `1, 3, p, p − 1, p + 1` (true for `q = 2p + 1`, `p ≥ 3`). -/
theorem germain_of_little {k q : ℕ} (hp : Library.EPrime (2 * k + 1)) (hq : Library.EPrime q)
    (hlittle : ∀ a : ℤ, (q : ℤ) ∣ a ∨ (q : ℤ) ∣ a ^ (2 * (2 * k + 1)) - 1)
    (h1 : ¬ (q : ℤ) ∣ 1) (h3 : ¬ (q : ℤ) ∣ 3) (hP0 : ¬ (q : ℤ) ∣ Trial.oddCount k)
    (hP1 : ¬ (q : ℤ) ∣ Trial.oddCount k - 1) (hP2 : ¬ (q : ℤ) ∣ Trial.oddCount k + 1)
    {x y z : ℤ} (hx : ¬ ((2 * k + 1 : ℕ) : ℤ) ∣ x) (hy : ¬ ((2 * k + 1 : ℕ) : ℤ) ∣ y)
    (hz : ¬ ((2 * k + 1 : ℕ) : ℤ) ∣ z) : x ^ (2 * k + 1) + y ^ (2 * k + 1) ≠ z ^ (2 * k + 1) := by
  rw [← oddCount_cast] at hx hy hz
  exact germain_first_case (powRes_of_little hq hlittle) h1 h3 hP0 hP1 hP2 (cop_oddCount hp) hx hy hz

end LeanBoard.FermatEra.Trial2
