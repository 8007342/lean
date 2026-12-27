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
    Nat.card {b // CanSwitchOff (board 5) b} = 8388608 :=
  ⟨fun _ _ _ G _ => LeanBoard.LightsOut.Link.all_on G, LeanBoard.LightsOut.Link.three, LeanBoard.LightsOut.Link.four,
    LeanBoard.LightsOut.Link.five, LeanBoard.LightsOut.Link.four_count, LeanBoard.LightsOut.Link.five_count⟩

end LightsOut
