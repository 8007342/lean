by: Claude

This is a textbook fact, and others proved it in a prover before us. Two of the three parts are in [Stephen Cook’s text for Clay](ref:paper-npc-cook). Frank J. Balbach proved the first and the third part [in Isabelle](ref:paper-npc-isabelle), in January 2023. The project pvsnp has [all three parts in Lean](ref:paper-npc-makefun), with the same machines as ours. The collection open-math-agents has [the first part for one fixed question, 3-SAT](ref:paper-npc-oma). Ours is a further proof, for our own definitions.

Two things first. **We show no NP-complete question here.** That there is one is the theorem of Cook and Levin, which we have not proved. **And nobody knows whether P and NP are equal.** The theorem begins with “if”, and it does not answer this.

$A$, $B$ and $C$ are yes-or-no questions about strings of bits. P is the class of questions that one machine answers in [polynomial time](ref:polynomial-time). We call them fast. NP is the class of questions where a yes can be checked in polynomial time, with the help of [a certificate](ref:certificate).

Let $B$ be [NP-complete](ref:np-complete). The theorem has three parts:

1. $B$ is fast exactly when P and NP are equal.
2. A question is in NP exactly when it reduces to $B$.
3. If $B$ reduces to $C$, and $C$ is in NP, then $C$ is NP-complete too.

## One word with two halves
lean: NPHard, NPComplete

$A$ reduces to $B$ if a quick rule turns each question of $A$ into a question of $B$ with the same answer. This is called [a reduction](ref:reduction). The word can mislead. $A$ does not become harder or larger. Whoever can answer $B$ can also answer $A$, so $B$ is the harder one of the two, or they are equally hard.

“$B$ is NP-complete” says two things:

- **$B$ is NP-hard:** every question in NP reduces to $B$. Each one may have its own rule.
- **$B$ is in NP:** a yes of $B$ can itself be checked quickly.

The proof uses the two halves in different places. It is worth watching which one.

## From one fast answer to all
lean: np_complete_fast
figure: np-complete-fast-relay

Suppose that $B$ is fast. Take any question $A$ in NP. As $B$ is NP-hard, $A$ reduces to $B$. By [an earlier theorem](ref:paper-reduction-to-p), what reduces to a fast question is fast. So $A$ is fast.

This works for every $A$ in NP. So all of NP lies inside P. That P lies inside NP is [the easy direction](ref:paper-p-in-np), and it always holds. So the two classes are equal.

Only the hard half was used here. $B$ need not be in NP for this direction.

The picture has an example with small limits. Suppose that the rule needs at most $n^2$ steps and writes at most one symbol in a step. Suppose that the machine for $B$ needs at most $m^2$ steps. A question $x$ of 10 bits becomes a question of at most 110 bits. All steps together are at most $12422$.

## And back
lean: np_complete_fast
figure: np-complete-fast-worlds

Now suppose that P and NP are equal. $B$ is in NP, because this is the other half of “NP-complete”. So $B$ is in P. That is all.

So there are only two cases, and the picture shows both. If P and NP are equal, every NP-complete question is fast. If they differ, none of them is. It cannot be that one is fast and another is not.

## Exactly the questions that reduce to B
lean: NPComplete.mem_NP_iff

The second part has two directions again.

- **If $A$ is in NP, then $A$ reduces to $B$.** This is what NP-hard means.
- **If $A$ reduces to $B$, then $A$ is in NP.** Here we need that $B$ is in NP. A certificate for the question of $B$ is also good for the question of $A$. The checker for it is built in [the theorem on reductions and NP](ref:paper-reduction-to-np).

So one question $B$ is enough to say what NP is: all questions that reduce to $B$, and no others.

## Handing it on
lean: NPHard.of_reduces, NPComplete.of_reduces
figure: np-complete-fast-chain

Let $B$ reduce to a question $C$. Take any $A$ in NP. One rule turns $A$ into $B$, and another turns $B$ into $C$. Do one after the other. Two quick rules in a row are a quick rule. So $A$ reduces to $C$, and $C$ is NP-hard. If $C$ is also in NP, it is NP-complete.

Mind the direction. The questions of $B$ are turned into questions of $C$. The other way round would show nothing new: if $C$ is in NP, it reduces to $B$ anyway.

This is how a new question is usually shown to be NP-complete. Nobody goes through all of NP again. One known NP-complete question is enough to start from. The Cook–Levin theorem gives the one to begin with.

## Why the condition is needed
figure: np-complete-fast-needed

Take the question that always says no. It has a fast answer, and it is in NP. Does this answer help with other questions? No. Whatever a rule makes out of a string, the answer is no. So no question that has a yes reduces to it.

This question is not NP-complete, and [we checked that in Lean](ref:paper-npc-test). For it the second and the third part are false. And if the first part were claimed for this question too, it would say that P and NP are equal. The condition keeps that out.

## What it says, and what it does not

- **It says “if”.** It does not say that an NP-complete question has a fast answer. It does not say that none has.
- **It gives no NP-complete question.** All three parts speak about any such $B$. Without the Cook–Levin theorem, nothing on this page shows that there is one.
- **“Fast” is not “quick in practice”.** It means at most a polynomial number of steps. Take the limits from the picture again, and a computer that does a billion steps in a second. For $n = 1000$ the limit is about 17 minutes. For $n = 10000$ it is about 116 days.
- **It gives no machine.** If somebody found a fast answer to an NP-complete question, one would still need the rule for each other question. The theorem says that there is a rule, and does not write it down.
