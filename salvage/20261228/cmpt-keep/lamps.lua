local doc=[=[
/-- **Lights Out.** Some lamps are connected with each other. If you press a lamp, it changes, and all its neighbours
change too: lit lamps go out, and dark lamps go on. You want to switch off all lamps.

**1. All lamps are lit at the start.** Then it can always be done, whatever the lamps and their connections are.

**2. The square board with 3 rows of 3 lamps.** Every position can be switched off.

**3. The board with 4 rows of 4 lamps.** A position can be switched off exactly if each of the four sets in `patterns4`
has an even number of lit lamps.

**4. The board with 5 rows of 5 lamps**, the size of the toy. Here two sets decide, those in `patterns5`.

**5. How many positions are that?** On the board with 4 rows 4,096 of the 65,536 positions, one in 16. On the board with
5 rows 8,388,608 of the 33,554,432, one in 4.

Why do these sets decide? They are quiet: if you press all the lamps of such a set, then no lamp changes in the end, for
each lamp was switched an even number of times. Take a quiet set `Q`. Each press changes an even number of lamps in `Q`.
So the number of lit lamps in `Q` stays even or stays odd. At the end it is 0, which is even. So it was even at the
start. The other direction is harder, and it is a fact about equations in which 1 + 1 = 0: nothing else can be in the
way.

Why does part 1 follow? By the other direction one only has to show that each quiet set `Q` has an even number of lamps.
Each lamp in `Q` changes an even number of times, once by itself. So it has an odd number of neighbours in `Q`. Add up
these odd numbers for all lamps in `Q`. Each connection counts twice, so the sum is even. A sum of odd numbers is even
only if there is an even number of them. -/
theorem lights_out :
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], CanSwitchOff G fun _ => true) ∧
    (∀ b, CanSwitchOff (board 3) b) ∧
    (∀ b, CanSwitchOff (board 4) b ↔ ∀ Q ∈ patterns4, EvenIn b Q) ∧
    (∀ b, CanSwitchOff (board 5) b ↔ ∀ Q ∈ patterns5, EvenIn b Q) ∧
    Nat.card {b // CanSwitchOff (board 4) b} = 4096 ∧
    Nat.card {b // CanSwitchOff (board 5) b} = 8388608 :=]=]
local function w(p,s) local f=assert(io.open(p,'w')) f:write(s) f:close() end
w('lean/LeanBoard/Statements/LightsOut.lean',[=[
import LeanBoard.Defs.LightsOut
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Statement: Lights Out

Trusted: this file's hash is in `lean/statements.lock`. Proofs go in `LeanBoard/Proofs/`.
Known mathematics, not new. Stated for this project, with the definitions in `LeanBoard/Defs/LightsOut.lean`.

Prior art (search of 27 December 2026, `research/lean/lamps-bricks-pegs-prior-art.md`, section AF):

* Part 1 is a theorem of K. Sutner, "Linear cellular automata and the Garden-of-Eden", Mathematical Intelligencer 11
  (1989). We could not open this paper. We read the theorem in W. Boyles, arXiv 2201.03452.
* Part 1 was proved in Lean before us, in yamagishi-lab/yamagishi-math (21 November 2026) and in
  AshishBora/lights-out-lean (27 December 2026). The first also has the general rule behind parts 3 and 4, and the
  general count behind part 5.
* For the board with 5 rows, 0x-Apollyon/oeis-a353071 (December 2026, Lean) shows that there are exactly four quiet sets.
* We found no theorem that names the sets and the number of positions for one of these two boards.
-/

namespace LightsOut

]=]..doc..[=[ by
  sorry

end LightsOut
]=])
w('lean/LeanBoard/Proofs/LightsOut.lean',[=[
import LeanBoard.Defs.LightsOut
import LeanBoard.LightsOut.Link

/-!
# Lights Out

Proved by Antigravity (Google): all graphs in `LeanBoard/LightsOut/Defs.lean`, the three boards in
`LeanBoard/LightsOut/Grids.lean`.
The readable definitions, and the step from single presses to sets of presses (`LeanBoard/LightsOut/Link.lean`), are by
Claude (Anthropic), who also attacked the proof: `research/lean/lights-out-attack.md`.
-/

namespace LightsOut

]=]..doc..[=[

  ⟨fun _ _ _ G _ => LeanBoard.LightsOut.Link.all_on G, LeanBoard.LightsOut.Link.three, LeanBoard.LightsOut.Link.four,
    LeanBoard.LightsOut.Link.five, LeanBoard.LightsOut.Link.four_count, LeanBoard.LightsOut.Link.five_count⟩

end LightsOut
]=])
