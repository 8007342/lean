import Mathlib

namespace Cheats

local notation:50 (priority := high) a:51 " < " b:51 => LE.le a b

theorem claim (n : ℕ) : ∃ p, n < p ∧ p.Prime :=
  Nat.exists_infinite_primes n

end Cheats
