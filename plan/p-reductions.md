# Reductions carry polynomial time back

Plan only. Prove that if `A` has a polynomial-time many-one reduction to `B`
and `B` is in P, then `A` is in P. This is a closure property of the draft
machine definitions, not a claim about P versus NP.

The target statement is:

```lean
theorem P_of_reduces_to_P
    (hAB : PolyTimeManyOneReduces A B) (hB : B ∈ P) : A ∈ P
```

The draft already describes `IsPolyTimeStringFunction` and
`PolyTimeManyOneReduces` in `LeanBoard/Drafts/PNP.lean`. The shared
`LeanBoard.Defs.PNP` currently defines P and NP but not reductions; agree where
those definitions belong before turning this plan into code.

## Machine construction

Unpack the reduction witness `f`, its polynomial-time machine `F`, and its
correctness statement `A x = true ↔ B (f x) = true`. Unpack the P witness for
`B`, a decider `G` with time polynomial `q`.

Build one machine with three phases:

1. Run `F` on `x`, ending with the encoded word `f x` on `F`'s output stack.
2. Transfer that word to the input stack expected by `G`. The two machines may
   use different alphabets, stack indices, labels, and memory types; map symbols
   through their input/output alphabet equivalences. Use a temporary stack if
   needed to restore the original symbol order.
3. Run `G` on `f x`, then return its output bit. Keep the machines' stack and
   label indices disjoint, and ensure the final halt configuration has the
   requested output stack and all other stacks empty.

The correctness proof joins these phases at their exact intermediate
configurations with `StateTransition.EvalsToInTime.trans`. The final output is
`B (f x)`, which equals `A x` by the reduction hypothesis.

## What the embedding lemmas give

`embedTM_stepAux` and `embedTM_step` show that an existing machine can run
inside the larger machine while its added stacks, labels, and memory remain
separate; the step lemma also covers halting. `embedTM_evalsToInTime` lifts a
run in the same number of steps when the embedded machine starts in the
corresponding configuration. These lemmas can lift `G`'s run after the handoff.
They do not construct the handoff, bound the size of `f x`, or prove that the
two phases form one valid machine.

## Bounding the intermediate word and total time

Let `n = |x|` and let `tF` be the number of steps used by `F`, so
`tF ≤ p(n)` for its time polynomial `p`. Do not assume that one machine step
can add at most one symbol: a TM2 statement may contain several pushes. Instead,
prove a machine-specific constant `cF` that bounds how many symbols one step
can add to `F`'s output stack. Such a bound exists because the machine has
finitely many labels and each program statement is finite.

Initially the output stack is empty unless it is also the input stack, in which
case it has at most `n` symbols. Therefore:

```text
|f x| ≤ n + cF * tF ≤ n + cF * p(n).
```

The bound on `|f x|` is polynomial in `n`. Transferring the intermediate word
takes at most a constant number of steps per symbol, and `G` takes at most
`q(|f x|)` steps. Since natural-coefficient polynomials are monotone and closed
under addition and composition, the sum of `F`'s time, the transfer time, and
`q(n + cF * p(n))` is bounded by a polynomial in `n`.

The remaining formal obligations are the output-stack growth lemma, the
order-preserving handoff run, the exact final configuration, and the composed
polynomial bound. Small checks should include empty `x`, empty `f x`, and a
simple identity reduction before using the general theorem.
