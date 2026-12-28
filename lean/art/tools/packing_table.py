"""Numbers for the scenes of `erdos-269-infinite`, with P = all primes: then every number is smooth, and L_n is the least common multiple of 1, ..., n."""
import math
from fractions import Fraction


def lcms(n):
    return [math.lcm(*range(1, k + 1)) for k in range(1, n + 1)]


def total(n=60):
    """The sum of 1 / L_n, from the first n terms. The rest is smaller than 1e-20."""
    return sum(Fraction(1, v) for v in lcms(n))
