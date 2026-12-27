# P is contained in NP: the machine, step by step

Owner: Copilot, `work/4047-pnpc`. Claude reads and compiles each push.
State: **done** on 27 December 2026 (`ac1259b`). The proof is in `lean/LeanBoard/PNP/`, the statement in `lean/LeanBoard/Statements/PInNP.lean`,
and it is on the board as `p-in-np`. What follows is the plan as it was at `0dc03f1`, when `extendTM_stepAux` was proved.

## Why the wrapper must be more general
At `0dc03f1` the extra stacks have the alphabet `Unit`, the extra labels only halt, and the memory `σ` is that of the old machine.
Such a wrapper can carry the old machine, but it cannot do work of its own: it cannot take a pair apart.
The proof of `extendTM_stepAux` stays nearly the same when these three become parameters.

## The general wrapper
`embedTM (tm) (K') (Γ') (Λ') (σ') (k₀' : K') (main' : Λ') (prog : Λ' → Stmt …)`, all finite:
- stacks `tm.K ⊕ K'`, labels `tm.Λ ⊕ Λ'`, memory `tm.σ × σ'`
- old labels run the old program and leave the second part of the memory alone
- the input stack is `inr k₀'`, the first label is `inr main'`; the output stack stays `inl tm.k₁`
- `embedCfg c s' T`: the configuration `c`, with memory `s'` and extra stacks `T` beside it

## Steps
| | Says | Notes |
|---|---|---|
| N1 | `stepAux` of an embedded statement is the embedded `stepAux` | as `extendTM_stepAux`, by induction on the statement |
| N2 | one step: `step (embedCfg c s' T) = (step c).map (embedCfg · s' T)` | also when the machine halts |
| N3 | a run of `tm` lifts, with the same number of steps | induction on the run |
| N4 | the program for pairs, with one extra stack `aux` and one remembered symbol | phase 1: move the first part from the input to `aux`; phase 2: throw the second part away; phase 3: move `aux` to `tm.k₀` |
| N5 | from the encoded pair `(x, w)` the program reaches `embedCfg (initial configuration of tm on x) …` with both extra stacks empty | moving twice restores the order; at most `2·|x| + |w| + 3` steps, or a similar bound |
| N6 | N5 and N3 joined: `(x, w) ↦ L x` is computed in polynomial time | the time: `2n + 3 + p(n)`; replace `p` by a polynomial that never decreases (natural coefficients do that) |
| N7 | `P ⊆ NP` | certificate bound 0, the certificate is `[]` |

At the end every stack except the output must be empty. The old machine empties its own; the extra ones are empty since N5.

## What this will not say
Nothing about P = NP. It is the easy inclusion, and a test of our definitions: definitions for which it failed would be wrong.
