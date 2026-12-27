# Bonse statement and proof audit

Reviewed the trusted statement, proof wrapper, implementation, and tests at
work/4197-bons (8a864962). The statement matches the maximum claim and the
strict inequality. The wrapper uses the pigeonhole proof.

The condition 1 < m < n is empty for n = 0, 1, and 2. All three satisfy the
property, and the maximum claim still holds. Qualify “the full list” in the
prose with “positive integers”, as in the test's hypothesis 1 ≤ n. The
product uses indices 0 through n − 1 and squares the prime at index n.
At n = 0 the empty product is 1 and the square is 4. At n = 4 the product
is 210 and the square is 121.

In the pigeonhole step A ≥ 7, so each jA − 1 in the source interval exceeds 1.
Its least prime factor cannot divide A. If every least factor is below P n,
the indices land in [k,n), with n − k places for P k − 1 inputs. A collision
gives a prime q dividing (b − a)A. It must divide the positive difference
b − a < P k, forcing q to divide A after all. The split at k = ⌊(n − 2)/2⌋
leaves at least k + 1 factors in the second block for n ≥ 10. The proof
computes indices 4 through 9 directly.

For n > 30, the square of the first missing prime is composite and coprime to
n, so it bounds n from above. Missing 2, 3, or 5 bounds n by 25 or less.
Missing 7 forces 30 to divide n, and the bound 49 rules out a larger multiple.
A later missing prime contradicts the strict product inequality.

Independent finite arithmetic reproduced the positive list through 10,000
and the inequality at indices 4 through 100. Lean was reviewed by source
inspection.
