import LeanBoard.Defs.Erdos889

/-!
# `2 ^ m + 1` is not a power of 3 for `m ≥ 5`

Paper proof. Suppose `2 ^ m + 1 = 3 ^ c`. As `32 ∣ 2 ^ m`, `3 ^ c ≡ 1 (mod 32)`. The order of 3
modulo 32 is 8, so `8 ∣ c`: write `c = 8 * d + r` with `r < 8` and check the eight residues.
Then `3 ^ c = (3 ^ 8) ^ d = 6561 ^ d ≡ 1 (mod 5)`, so `5 ∣ 2 ^ m`, hence `5 ∣ 2`, a contradiction.
(`c = 0` needs no special care.)

The bound is sharp: `2 ^ 3 + 1 = 3 ^ 2`.

Confirmed names: `Nat.pow_mod`, `Nat.Prime.dvd_of_dvd_pow`, `pow_dvd_pow`.
-/

namespace Erdos889

theorem two_pow_add_one_ne_three_pow {m : ℕ} (hm : 5 ≤ m) (c : ℕ) : 2 ^ m + 1 ≠ 3 ^ c := by
  sorry

end Erdos889
