by: Claude

Take a yes-or-no question $L$ about strings of bits. Suppose that a machine $M$ answers it in polynomial time. We must show that a yes can be checked in polynomial time, with the help of a second string $w$.

The idea is one sentence: the checker ignores $w$ and finds the answer by itself. In the official text for Clay, [Stephen Cook](ref:paper-cook-pvsnp) calls this trivial. On paper nothing more is needed. A proof in Lean must also build the machine that ignores $w$, and count its steps.

This is the easy direction. It says nothing about whether P and NP are equal, and that is the prize problem.

## What has to be built

$M$ is [a machine with stacks](ref:stack-machine). It expects $x$ alone on its input stack. The checker gets $x$ and $w$ together, one after the other. Each symbol has a mark that says if it is from $x$ or from $w$.

So $M$ cannot run on this input. The checker must first clear $w$ away.

There is also a rule for the end. When a machine stops, the answer is on its output stack, and all other stacks are empty. In our definitions this is part of what “the machine gives this answer” means. $M$ keeps this rule, because we assume that it answers $L$. The checker must keep it too. So it may not just put $w$ aside on another stack and leave it there.

## A machine inside a machine
lean: embedTM, embedTM_step, embedTM_evalsToInTime

Build a larger machine that contains $M$. It has all stacks of $M$ and two more, and all program lines of $M$ and three more. While it runs the lines of $M$, it does not touch the new stacks.

Lean proves that one step of $M$ is one step of the larger machine, and that the new stacks stay as they are. This holds for the first step, for the second, and so on to the end. So a run of $M$ with $m$ steps is a run of the larger machine with $m$ steps, and the answer is the same.

## Clear the second string away
lean: pairProgram, pairWrapperRun

The three new lines do this work, one symbol at each step:

1. Move the symbols of $x$ from the input to a spare stack. On a stack the last one in is on top. So $x$ now lies there in reversed order.
2. Take off the symbols of $w$ and forget them.
3. Move $x$ from the spare stack to the input stack of $M$. This turns the order round again, so $x$ is right.

Then the first line of $M$ takes over. Let $n$ be the length of $x$ and $w$ together. These three parts need at most $2n + 3$ steps. For example, for $x = 1011$ and $w = 010$ that is at most $17$.

## The time is still polynomial
lean: pairTM_outputsInTime, pairTM_firstProjectionInPolyTime

Let $p$ be the polynomial for $M$. $M$ gets only $x$, so it needs at most $p(|x|)$ steps. But the time of the checker is counted in $n$, the length of $x$ and $w$ together. As $x$ is a part of this, $|x| \le n$.

In our definitions the coefficients of such a polynomial are $0, 1, 2, \dots$ and never negative. So $p$ never falls when its input grows, and $p(|x|) \le p(n)$. With the $2n + 3$ steps from above, the checker needs at most
$$2n + 3 + p(n)$$
steps. That is a polynomial in $n$, so the checker runs in [polynomial time](ref:polynomial-time).

The rule for the end holds as well. $M$ leaves its own stacks empty, except the one with the answer. The two new stacks have been empty since the third part.

## The certificate is empty
lean: p_in_np, P_subset_NP

The definition of NP also asks for a polynomial that limits the length of [the certificate](ref:certificate) $w$. Take the polynomial $0$. Then only the empty string is allowed.

- If $L(x)$ is yes, the checker accepts $x$ with the empty string.
- If the checker accepts $x$ with some $w$, then $L(x)$ is yes, because the checker answers $L(x)$.

So $L$ is in NP.

The opposite question, with yes and no exchanged, is quick to answer as well: the same machine does it, with its answer read the other way round. GitHub Copilot proved this in Lean, and so [both the question and its opposite are in NP](ref:paper-pnp-complement): `mem_NP_and_complement_of_mem_P`.

## Why prove something so easy?

It tests the definitions. A small mistake in them can make NP empty, or make it contain every question. Then a statement about P and NP in Lean would say something else than we think. With this theorem, a definition of NP that is too small for P is excluded. Other mistakes are not.

[A second test](ref:paper-pnp-test) takes the question “is the first bit 1?”. Lean checks that a small machine answers it in at most $n + 2$ steps. So P has a question in it with an answer that depends on the input.

Lean proofs of this theorem with the same kind of machine were there before, [by AItoBit](ref:paper-aitobit-pnp) and [in the project pvsnp](ref:paper-makefun-pnp).
