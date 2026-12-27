by: Claude

The claim: however large a whole number $n$ you pick, there is a prime $p$ with $n \le p$.

## One line from Mathlib
id: one-line
kind: borrowed
say: Mathlib, Lean’s library of mathematics, already has this theorem. Our proof hands it the number $n$.
lean: exists_prime_ge
figure: example-exists-prime-ge-next
example: Take $n = 20$. Mathlib’s theorem, given $20$, says: there is a $p$ with $20 \le p$ and $p$ prime. That is our claim for $20$, word for word. One such $p$ is $23$.

The proof is one line. It uses Mathlib's theorem `Nat.exists_infinite_primes`, which says exactly this, so nothing new is proved here. The page is a test that the tools, the Mathlib cache and the checker accept an honest proof.

In Lean a theorem can be used like a function. Give `Nat.exists_infinite_primes` a number, and it gives back a proof of the claim for that number. Our whole proof is this one handing over.

## Why it is true
id: euclid
kind: idea
say: Euclid’s idea, about 2,300 years old: build a number that none of $2, 3, \dots, n$ divides. Its smallest prime factor must be larger than all of them.
example: Take $n = 5$. Then $5! + 1 = 121$, and its smallest prime factor is $11$. And $5 \le 11$.

Euclid's idea: multiply all the numbers from $1$ to $n$ and add one. The result $n! + 1$ is larger than $1$, so it has a prime factor $p$. No number from $2$ to $n$ divides $n! + 1$, since each leaves the remainder $1$. So $p$ is larger than $n$.

Below are the four moves of Mathlib's own proof. Each is one line of Lean.

### Build a number
id: build
say: Take $n! + 1$, and call its smallest factor above $1$ by the name $p$.
example: $n = 5$: $1 \cdot 2 \cdot 3 \cdot 4 \cdot 5 + 1 = 121 = 11 \cdot 11$, so $p = 11$. And $n = 4$: $24 + 1 = 25 = 5 \cdot 5$, so $p = 5$.

`n !` is the factorial: the product $1 \cdot 2 \cdots n$. `minFac m` is the smallest number above $1$ that divides $m$. The word `let` gives a thing a name for the rest of the proof.

### It is prime
id: prime
say: The smallest factor above $1$ of a number that is not $1$ is always a prime.
example: $121$ is not $1$, and its smallest factor above $1$ is $11$. If $11$ had a smaller factor above $1$, that would be a smaller factor of $121$ too.

The word `have` states a small fact and proves it at once. Here there are two: `f1` says that $n! + 1$ is not $1$, and `pp` says that $p$ is prime. The second uses the first.

### It is at least n
id: large
say: If $p$ were at most $n$, it would divide $n!$ and also $n! + 1$, so it would divide $1$. No prime does.
example: $n = 5$: dividing $121$ by $2, 3, 4, 5$ leaves the remainder $1$ each time: $121 = 2 \cdot 60 + 1 = 3 \cdot 40 + 1 = 4 \cdot 30 + 1 = 5 \cdot 24 + 1$.

This is a proof by contradiction. `fun h =>` says: suppose `h`, that $n \ge p$. Then `h₁` and `h₂` follow, and `pp.not_dvd_one h₂` says that this cannot be.

### Hand over the three things
id: hand-over
say: A proof of “there is p with two properties” is three things in pointed brackets: the number, and a proof of each property.
example: For $n = 5$ the three things are $11$, a proof of $5 \le 11$, and a proof that $11$ is prime.

`⟨p, np, pp⟩` is the whole answer. This is how every proof of a statement with `∃` ends: by showing the thing.
