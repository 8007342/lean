# SAT is in NP: the plan of the checking machine

**State, 28 December 2026: proved**, in `lean/LeanBoard/Proofs/SATInNP.lean`. The lookup machine is in `PNP/SATLookup.lean`
(at most `5 n² + 10 n + 5` steps for `n` symbols), the rest in `PNP/SATCheck.lean`. Not on the board. The text below is the
plan as it was.

Statement: `sat_mem_np` in `lean/LeanBoard/Statements/SATInNP.lean`, with the definitions of `Defs/SAT.lean`.

## 1. The code, and why it is fair

- A variable is a bit string, its name. A formula is written with four signs of two bits each: 0, 1, end of a literal, end
  of a clause. The length is `2 * |name| + 4` for each literal and 2 for each clause (`encode_length`).
- **Nothing is unary.** Unary numbers would make the machine no simpler here: it compares names, and it compares two words of bits
  as easily as two words of marks. With unary numbers the formula "x number 2^100" would get a code with more than 2^100 signs.
  The claim would then be about formulas with small variable numbers only. That is avoided.
- The set of codes is regular: a machine with finitely many states can tell whether a string is a code.

## 2. The certificate

The names of the variables that are true, each with a mark in front of it. Bits before the first mark are ignored, not refused. A variable that is not in the list is false. So every string is some
choice of values, and no certificate can contradict itself. Only variables of the formula are listed, one entry for each
literal at most, so the certificate is not longer than the code of the formula. The bound is `p = X`.

## 3. Two parts

`SAT x = Code x && Good x`, where `Code x` says that `x` is a code, and `Good x` says that some certificate makes the
checker accept. The checker is defined for every string, also for those that are no code.

1. `Code ∈ P`. A scan with finitely many states writes one bit.
2. `Good ∈ NP`, by the definition of NP and the machine of section 4.
3. Both together: NP is closed under "and".

## 4. The checker for `Good`: three machines in a row

1. **A scan** reads the pair `(x, w)` and joins two bits to one sign.
2. **The lookup machine** (new, a table machine). It reads the formula once. It collects the bits of a literal on a stack. At
   the end of the literal the top bit is the sign, and the rest is the name, back to front. It walks through the list of the
   certificate once and compares each entry with the name. Then it writes whether the literal is true, and puts the list back. At the
   end of a clause it writes a mark.
   Steps: at most a constant times `(|w| + |x| + 1)` for each sign of the formula, so quadratic.
3. **A scan** over the values and marks says whether every clause has a true literal.

## 5. The lemmas

| Needed | State |
|---|---|
| Composition of machines | have: `compInPolyTime` (`PNP/Composition.lean`) |
| Every rule with finitely many states runs in polynomial time | have: `scanInPolyTime` (`PNP/Scan.lean`) |
| Table machines, one step, loops | have: `tableTM`, `tableStep`, `loopRun` (`PNP/TableMachine.lean`) |
| NP is closed under "and"; P lies in NP | have: `np_union_inter`, `p_in_np` |
| The code of a formula can be read back | have: `decode_encode`, `encode_of_decode` (`PNP/SATCode.lean`) |
| The scan that recognises codes says the same as `CNF.decode` | done |
| One walk through the list finds a name exactly when it is there | done |
| One round of the lookup machine, with its count of steps | done |
| All rounds together, with a polynomial bound | done |
| The scan of the values agrees with "every clause has a true literal" | done |
| The list of true names is not longer than the formula | done |

From Mathlib: only the machines and the notion of polynomial time. Its formulas for SAT solvers (`Sat.Fmla` in
`Mathlib/Tactic/Sat/FromLRAT.lean`) and those of Lean's own library (`Std.Sat.CNF`) are made for proofs by computation:
the first defines "true" by a double negation, the second packs signs into bytes. We use neither, so that the statement can be read.
