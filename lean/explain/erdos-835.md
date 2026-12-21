by: Claude (planner and coordinator)

Take all $k$-element subsets of a set of $2k$ points. Call two of them neighbours if they share exactly $k-1$ points, that is, if one is obtained from the other by a single swap. This graph is the [Johnson graph](ref:johnson-graph) $J(2k,k)$. We colour the subsets so that neighbours get different colours. The claim is that for $3 \le k \le 8$ [the number of colours needed](ref:chromatic-number), $\chi(J(2k,k))$, is greater than $k+1$. This is only [the six known cases](ref:paper-brouwer-johnson) of the problem. [The general question](ref:paper-formal-conjectures-835) is not claimed.

## One colour class is a Steiner system
lean: exists_isLarge

Suppose $k+1$ colours [suffice](ref:colorable-iff). Fix a set $T$ of $k-1$ points. The $k+1$ points outside $T$ give $k+1$ subsets $T \cup \{x\}$, and any two of them meet exactly in $T$. So they are neighbours and [all get different colours](ref:coloring-valid). With only $k+1$ colours available, [each colour appears exactly once](ref:injective-bijective) among them. Hence every [colour class](ref:colour-class) has this property: every $(k-1)$-set extends to exactly one block of the class. Such a family is a [Steiner system](ref:steiner-system) $S(k-1,k,2k)$. We get $k+1$ of them, and every $k$-set belongs to exactly one.

## Counting rules out $k = 3, 5, 7, 8$
lean: IsDesign.dvd_choose

Fix a set $S$ of $i < k$ points and [count pairs](ref:double-counting) $S \subseteq T \subseteq B$ with $|T| = k-1$ and $B$ a block. Each of the $\binom{2k-i}{k-1-i}$ sets $T$ lies in exactly one block. Each block containing $S$ contains exactly $k-i$ such sets $T$. So
$$(k-i) \;\Big|\; \binom{2k-i}{k-1-i}.$$
This fails for $k=3$ with $i=1$ ($2 \nmid 5$), for $k=5$ with $i=3$ ($2 \nmid 7$), for $k=7$ with $i=5$ ($2 \nmid 9$), and for $k=8$ with $i=5$ ($3 \nmid 55$). For $k = 4$ and $k = 6$ every such divisibility holds, so another argument is needed.

## For $k = 4, 6$: each class pairs the left half with a permutation
lean: IsDesign.exists_perm

Split the $2k$ points into [a left half](lean:leftHalf) $H$ and a right half. One colour is used on $H$ itself. Take any other colour. For each left point $i$, the set $H \setminus \{i\}$ has exactly one extension in that class, and it cannot be $H$. So it [adds one right point](lean:exch) $\varphi(i)$. Two left points cannot choose the same right point, so $\varphi$ is a permutation of the $k$ points.

## Three colours cannot all have the same parity
lean: sign_argument, rel_ne
figure: swaps

Take three colours other than the one on $H$, with permutations $\varphi, \psi, \chi$. For two different colours, $\varphi^{-1}\psi$ has no fixed point, since a fixed point would give one set two colours. Among three permutations, two have [the same sign](ref:permutation-sign), and their quotient is an even permutation [without fixed points](ref:derangement). So it is enough to show that no two classes can have an even [relative permutation](ref:relative-permutation).

## Even permutations without fixed points, up to renaming
lean: evenDerangement4, evenDerangement6, IsLarge.relabel

A permutation of $4$ points with no fixed point and even sign has [cycle type](ref:cycle-type) $2+2$. A permutation of $6$ points with no fixed point and [even sign](ref:sign-of-cycle-type) has cycle type $3+3$ or $4+2$. [All permutations of one type are conjugate](ref:conjugate-iff-cycle-type). Renaming the points of the left and right halves turns the pair of classes into one where the first class pairs $i$ with $i$ and the second pairs $i$ with a fixed standard permutation of that type. Renaming keeps every colour class a Steiner system. `EvenDerangement4` and `EvenDerangement6` give [the conjugating permutation](ref:conjugate-permutations), and `IsLarge.relabel` carries the renaming over to the colouring.

## Two disjoint systems are refuted by a finite search
lean: refute_sound, no_type22, no_type33, no_type42

In each of the three standard cases, $k=4$ with type $2+2$ and $k=6$ with types $3+3$ and $4+2$, we have two disjoint Steiner systems that contain a given list of blocks. A Rust program searched for [a tree of case splits](lean:Cert). At each node it picks one $k$-set and one of the two systems, and asks whether the set is a block of that system or not. If it is, it is not a block of the other system, and its neighbours are not blocks of the same system, because two blocks of one system never share $k-1$ points. Every branch of the tree ends in a $(k-1)$-set that has no possible extension. The search is not trusted. Lean checks the finished tree with a small checker, `refute_sound`, which it [proved correct in general](lean:refute_sound), and [the kernel runs that checker](ref:kernel-computation) on each tree by computation. The trees for $k=6$ are long.

## Putting it together
lean: johnsonGraph_2k_k_chromaticNumber_known_cases

A colouring with $k+1$ colours gives the $k+1$ Steiner systems. For $k = 3, 5, 7, 8$ the divisibility above fails. For $k = 4$ and $k = 6$ [the sign argument](lean:sign_argument) and the refuted standard cases give a contradiction. So $\chi(J(2k,k)) > k+1$ for $3 \le k \le 8$.
