# Audit of polynomial-time reduction to P

- **Verdict.** No statement blocker in `P_of_reduces_to_P` at `1b2d9322` or its board wrapper at `520569c4`.
- **Reduction.** One total map on finite bit strings has one machine and one time polynomial for every input. The equivalence preserves both yes and no, as in a Karp reduction.
- **Encoding.** Mathlib's `encodingList` encodes the list itself. The reducer's output and the decider's input therefore have the same encoding. The handoff translates between the machines' alphabet equivalences and restores the order.
- **Empty word.** The universal quantifier includes `[]`. Each handoff pass branches on whether a symbol exists, so an empty intermediate word takes two handoff steps.
- **Time.** With reducer bound `p` and machine push bound `c`, the intermediate length is at most `L(n) = n + c p(n)`, including when the input and output stacks coincide. With decider bound `q`, the joined bound is `p(n) + 2 L(n) + 2 + q(L(n))`.
- **Tests.** `CompositionTest.lean` checks a four-step empty copy, an asymmetric word in ten steps that is still running at nine, identity reduction, and impossibility of reducing always-yes to always-no. The concrete machine tests use identity alphabet equivalences.
- **Replay.** Lean 4.37.1 compiled the tests and board proof from `520569c4`. The separate statement template emitted its expected `sorry` warning. Sources are `LeanBoard/Defs/{PNP,Reductions}.lean`, `LeanBoard/PNP/{Composition,CompositionTest}.lean`, and Mathlib's `Computability/{Encoding,TuringMachine/Computable}.lean`.
