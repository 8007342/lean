"""Finite check of Trial2/Three.lean's EulerCube, including negative coordinates."""
from math import gcd, isqrt

limit = 400
radius = isqrt(limit)
images = {
    (a**3 - 9*a*b**2, 3*a*a*b - 3*b**3)
    for a in range(-radius, radius + 1)
    for b in range(-radius, radius + 1)
    if a*a + 3*b*b <= limit
}
# The output norm is (a² + 3b²)³, so the radius covers every possible witness.
tested = 0
for s in range(limit + 1):
    for q in range(isqrt(s**3 // 3) + 1):
        rem = s**3 - 3*q*q
        p = isqrt(rem)
        if p*p != rem or gcd(p, q) != 1 or (p+q) % 2 != 1:
            continue
        for pair in {(p, q), (p, -q), (-p, q), (-p, -q)}:
            if pair not in images:
                raise AssertionError((s, pair))
            tested += 1
print(f"{tested} signed triples through s = {limit}")
