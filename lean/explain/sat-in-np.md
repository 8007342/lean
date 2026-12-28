by: Claude

SAT asks one question about a formula. Can we choose true or false for each variable, so that the whole formula becomes true? This page shows that a right choice is quick to check.

This is a textbook fact, and [Stephen Cook’s text for Clay](ref:paper-sat-cook) gives the same reason. It has also been proved by machine many times before. Lennard Gäher and Fabian Kunze [proved it in Rocq](ref:paper-sat-rocq), and Frank J. Balbach [proved it in Isabelle](ref:paper-sat-isabelle) in 2023. We found it in at least 14 Lean projects, and eight of them use the same machines of Mathlib as we do. One of these is [lean-complexity-theory](ref:paper-sat-mcmorrod) by mcmorrod-web. [Our search](ref:paper-sat-search) lists them all.

What we add is small: a proof on the definitions of this site, and an explanation that a person can check step by step.

Three things first. **It is the easy half of the theorem of Cook and Levin.** The hard half says that every question in NP reduces to SAT, and it is not proved here. Others have proved it, also in Lean. **It does not say that a right choice can be found fast.** And it says nothing about whether P and NP are equal.

A formula here is an “and” of clauses. Each clause is an “or” of literals. A literal is a variable, or its opposite. Our example has two clauses:

$$(x \text{ or not } y) \text{ and } (y \text{ or } z)$$

Other forms are not covered. This form is common, but it is a restriction.

To show that SAT is in [NP](ref:np-class), we need [a certificate](ref:certificate) for each yes, and one machine that checks it in [polynomial time](ref:polynomial-time).

## A formula becomes a string of bits
lean: decode_encode, encode_injective, encode_length
figure: sat-in-np-code

A machine reads only bits. So each variable gets a name in bits. Here $x$ is 0, $y$ is 1 and $z$ is 10.

A formula is written with four signs: the bits 0 and 1, the end of a literal, and the end of a clause. A literal is its name, then one more bit, then the end. This last bit is 1 for the variable itself and 0 for its opposite. Each sign takes two bits. Our example has 15 signs, so its code has 30 bits.

From the code one can read the formula back. So two different formulas never have the same code.

Variable number 1000 can have a name of 10 bits. This matters. If numbers were counted out in strokes, some formulas would get a very long code. The time is measured by the length of the code, so the theorem would then say less.

## The certificate is a list of names
lean: items, chosen, trueNames, trueNames_length
figure: sat-in-np-certificates

The certificate lists the variables that are true. All others are false. So a certificate cannot contradict itself.

Each name has a mark in front of it. The mark is 10, and a bit $b$ of a name is written as $0b$. So 10 01 lists only $y$. The string 01 10 does not list $y$, because no mark stands in front of it. It lists only the variable with the empty name.

Bits before the first mark are ignored, not refused. A single bit that is left over at the end is ignored too. So every string is some certificate, and none is badly formed.

The list needs only variables of the formula. Then it is never longer than the code of the formula.

## One machine puts the values in
lean: walk, lookTM, lookWalk, lookInPolyTime
figure: sat-in-np-lookup

The machine reads the formula once, from left to right. At the end of each literal it walks through the list of true variables, and compares each entry with the name. If it finds the name, the variable is true. If not, it is false. Then it writes whether the literal is true, and winds the list back.

At the end of a clause it writes a mark.

There is one walk for each literal, and a walk takes at most a fixed number of steps for each sign. So the time grows like a square: for $n$ signs in the formula and the list together, it is at most $5n^2 + 10n + 5$ steps. In the picture $n = 18$, and the limit is $1805$.

## Does every clause have a true literal?
lean: verdict, satChecker, satChecker_isPolyTime, satisfiable_iff_certificate

A second, very simple machine reads the values. It says yes if each clause has at least one true literal.

A formula without clauses gets a yes: there is no clause that could fail. An empty clause gets a no: it has no literal that could be true.

Now both directions are there. If some choice makes the formula true, the list of its true variables is accepted. If a certificate is accepted, the values that it gives make the formula true. So a formula that nothing makes true has no accepted certificate.

## Is the string a formula at all?
lean: isCode_mem_P, SAT_eq, sat_mem_np
figure: sat-in-np-strings

Not every string is the code of a formula. SAT says no to those that are not. The checker does not look for such mistakes, so we ask this as a question of its own. One pass over the string answers it. The question is in P, and so [it is in NP](ref:paper-p-in-np).

SAT is now the “and” of two questions. Is the string the code of a formula? And is there a certificate that the checker accepts? Both are in NP. Two questions in NP, joined by “and”, [give a question in NP](ref:paper-np-union) again. So SAT is in NP.

## What it says, and what it does not

- **Quick to check is not quick to find.** Our example has 8 choices, and 4 of them are right. A formula with 100 variables has $2^{100}$ choices, a number with 31 digits. Nobody knows a method for SAT that is always fast.
- **It is the easy half.** Cook and Levin also showed that every question in NP reduces to SAT. We have not proved that. Others have, and [lean-complexity-theory](ref:paper-sat-mcmorrod) has the whole theorem in Lean.
- **P and NP.** Nothing here says whether they are equal.
- **Only an “and” of “or”s.** A formula of another form is no formula for us, and we do not say how to rewrite it.
