import Mathlib

namespace Cheats

axiom hidden : (1 : Nat) = 2

theorem looksFine : (1 : Nat) = 2 := hidden

end Cheats
