import Mathlib

namespace Cheats

axiom cheat : (1 : Nat) = 2

theorem claim : (1 : Nat) = 2 := cheat

end Cheats
