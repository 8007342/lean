by: Claude

Others proved this in Lean before us, and it is a textbook step. In the official text for Clay, [Stephen Cook](ref:paper-cook-reduction) has it as Proposition 1(a). [A Lean proof in the project lean-np-hardness](ref:paper-solresol-reduction) is dated August 2026 and uses the same kind of machine. Ours is a further proof, for our own definitions.

Think of a translator and a friend. You get questions in a language that you cannot answer in. The translator turns each question into one of another language, and the right answer stays the same. The friend answers questions in that other language. If both are quick, you can answer quickly too: translate, then ask.

In the theorem, $A$ and $B$ are yes-or-no questions about strings of bits. The translator is a machine that computes a function $f$. For every string $x$, the answer of $A$ for $x$ is the answer of $B$ for $f(x)$. This is called [a reduction](ref:reduction) from $A$ to $B$. “Quick” and “easy” mean [polynomial time](ref:polynomial-time), and nothing else.

The theorem says: if $A$ reduces to $B$, and $B$ is in P, then $A$ is in P. It does not say that $B$ is in P. That is a condition. And it does not say anything about whether P and NP are equal.

Here is an example. Question $A$: is there a 1 in the string? Question $B$: is the first bit a 1? The rule “leave out every 0” turns $A$ into $B$. For $0110$ it gives $11$, and both answers are yes. For $000$ it gives the empty string, and both are no. [Our files in Lean](ref:paper-reduction-example) have machines for the rule and for $B$, and get from the theorem that $A$ is in P. This $A$ is easy without the detour. It is an example to follow by hand.

## One machine out of two
lean: joinTM, embedTMRedirectHalt, embedTMRedirectHalt_outputsInTime

There are two machines, $F$ and $G$. $F$ translates: it computes $f$. $G$ answers $B$. Both are [machines with stacks](ref:stack-machine).

To be in P, the question $A$ needs one machine. So put both into one. The new machine has the stacks of $F$, the stacks of $G$ and one spare stack. It has the program lines of both.

First it runs $F$. Where $F$ would stop, the new machine goes on to the next part. Lean proves that this costs $F$ no extra step and does not change what it writes.

## Carry the translated question over
lean: handoffStmt, handoffRun

Now $f(x)$ lies on the output stack of $F$. But $G$ reads from its own input stack.

On a stack the last symbol in is on top. So moving a string once turns its order round. The new machine moves it twice:

1. From the output stack of $F$ to the spare stack. Now the order is reversed.
2. From the spare stack to the input stack of $G$. Now the order is right again.

If $f(x)$ has $m$ symbols, this takes $2m + 2$ steps. Each way takes one step for each symbol. Then it takes one more step, which finds that there is nothing left to move. So each way takes $m + 1$ steps, and there are two ways. For $m = 3$ that is $8$ steps.

## How long can the translated question be?
lean: output_length_le, stack_length_le_of_evalsToInTime, machinePushBound

This is the step that is easy to miss. The friend’s time is counted in the length of the question that the friend gets. That is the length of $f(x)$, not the length of $x$. If the translator could turn a short question into an enormous one, a quick friend would not help.

But a quick translator cannot write much. In one step a machine can put only a fixed number $c$ of symbols on a stack. That number belongs to the machine and not to the input. Let $n$ be the length of $x$, and let $p(n)$ be the limit for the steps of $F$. So in all its steps together $F$ writes at most $c \cdot p(n)$ new symbols.

There may be $n$ more. A machine may use one and the same stack for input and output. Then the $n$ symbols of the question lie there from the start, and they can be part of the answer. A machine that changes nothing writes no symbol at all, and its output still has length $n$.

Together, $f(x)$ has at most $n + c \cdot p(n)$ symbols. That is again a polynomial in $n$.

## Add up the time
lean: join_outputsInTime, compInPolyTime

Let $q(m)$ be the limit for the steps of $G$ on a question of length $m$. Put $m = n + c \cdot p(n)$. The whole run takes at most

$$p(n) + (2m + 2) + q(m)$$

steps. Here $q$ is put on top of $p$: it is $q(m)$ and not $q(n)$. And $m$ is itself a polynomial in $n$. If you put one polynomial into another, for example $n^2 + 1$ into $m^3$, you get a polynomial again. So the whole sum is one polynomial in $n$.

An example. Let $p(n) = n^2$, $q(m) = m^2$ and $c = 1$. Take a question of length $n = 10$.

- The translator needs at most $100$ steps.
- The translated question has at most $10 + 100 = 110$ symbols.
- To carry it over takes at most $222$ steps.
- The friend needs at most $110^2 = 12100$ steps.

Together that is at most $12422$. Who forgets the length and adds $p(10) + q(10)$ gets $200$, which is wrong.

So easy plus easy is easy, but it can be much slower than each part. Here two limits with a square make one with a fourth power.

## The answer is the right one
lean: P_of_reduces_to_P, p_of_reduces_to_p

At the end the output stack holds the answer of $B$ for $f(x)$. By the reduction that is the answer of $A$ for $x$. The other stacks are empty, as the definition of P asks. So one machine answers $A$ in polynomial time, and $A$ is in P.

## What it says, and what it does not

- **Mind the direction.** The questions of $A$ are turned into questions of $B$. An easy $B$ makes $A$ easy. An easy $A$ says nothing about $B$.
- **Read the other way round:** if $A$ is not in P, then $B$ is not in P. That is the same theorem, and [our tests](ref:paper-reduction-test) have it. The theorem names no question that is outside P.
- **“Easy” is a word about growth.** A limit such as $n^{100}$ counts as polynomial, and no real computer could wait for it.
- **The reduction must be quick.** Suppose that $f$ may be slow. Take for $B$ the easy question from above: is the first bit a 1? Now let $f$ do all the work. It finds the answer of $A$ by itself, and writes 1 for yes and 0 for no. $B$ is easy, but that says nothing about $A$: the hard work is hidden in $f$.

GitHub Copilot proved the parts up to the point where $F$ hands over, with the limit for the length. Claude proved the rest.
