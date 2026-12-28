"""Block-out for the picture of the Birch and Swinnerton-Dyer page: a far shore in the shape of y^2 = x^3 - x, with a boat at each of its rational points.

The water is where y^2 is smaller than x^3 - x: a round lake for x from -1 to 0, and a bay for x from 1 on. x runs to the right and y away from us, with a longer unit for y, as we
look from the side. The three boats lie at (-1, 0), (0, 0) and (1, 0). This curve has no other rational points (known long before; the program only tries small fractions).

    blender-python lean/art/tools/blockout_millennium_bsd.py OUT_DIR [--draft]
"""
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bpy  # noqa: E402,F401  (before mathutils)
import courtyard as Y  # noqa: E402
import lookout as L  # noqa: E402
import scene as S  # noqa: E402

from fractions import Fraction  # noqa: E402

NAME, UX, UY, X0, Y0 = "millennium-bsd", 8.0, 13.0, -0.3, 60.0
WATER, SAND, HULL, SAIL = (0.36, 0.58, 0.76), (0.92, 0.85, 0.66), (0.62, 0.30, 0.20), (0.98, 0.96, 0.90)


def points(top=60):
    """Rational points with a small x: if x = a / b is one, then x^3 - x is a square."""
    got = set()
    sq = lambda n: n >= 0 and math.isqrt(n) ** 2 == n
    for b in range(1, top):
        for a in range(-top * 4, top * 4):
            q = Fraction(a, b) ** 3 - Fraction(a, b)
            if q >= 0 and sq(q.numerator) and sq(q.denominator):
                got.add((Fraction(a, b), Fraction(math.isqrt(q.numerator), math.isqrt(q.denominator))))
    return sorted(got)


def build():
    P = points()
    assert P == [(-1, 0), (0, 0), (1, 0)]
    f = lambda x: math.sqrt(max(0.0, x ** 3 - x))
    at = lambda x, y: (X0 + UX * x, Y0 + UY * y)
    n = 60
    xs = [-0.5 - 0.5 * math.cos(math.pi * i / n) for i in range(n + 1)]
    loop = [at(x, -f(x)) for x in xs] + [at(x, f(x)) for x in reversed(xs[1:-1])]
    ys = [-1.7 + 7.6 * i / 190 for i in range(191)]        # the bay: for every y the one x from 1 on

    def root(y):
        a, b = 1.0, 6.0
        for _ in range(60):
            m = (a + b) / 2
            a, b = (m, b) if m ** 3 - m < y * y else (a, m)
        return a
    bay = [at(root(y), y) for y in ys]
    L.ground()
    names = []
    for k, pts in (("lake", loop), ("bay", bay)):
        cx = 60.0
        body = pts if k == "lake" else pts + [(cx + 60, pts[-1][1]), (cx + 60, pts[0][1])]
        L.flat(k, body, WATER, 0.03)                        # the water is for the painter
        m = pts + pts[:1] if k == "lake" else pts
        for i, (p, q) in enumerate(zip(m, m[1:])):          # the shore: a strip of pale sand along the curve
            names.append(S.capsule(f"shore-{k}{i}", (*p, L.LAND), (*q, L.LAND), 0.42, SAND).name)
        if k == "bay":                                      # its near part once more, for the painter: there the layer has faded out, above the wall
            for i, (p, q) in enumerate(zip(m[:26], m[1:])):
                S.capsule(f"near{i}", (*p, L.LAND - 0.02), (*q, L.LAND - 0.02), 0.42, SAND)
    boats = []
    for i, (x, y) in enumerate(P):
        px, py = at(float(x), float(y))
        s = 1 if i != 1 else -1
        boats.append(Y.front(f"boat{i}", [(px - 1.0, L.LAND + 0.75), (px - 0.65, L.LAND + 0.1), (px + 0.65, L.LAND + 0.1), (px + 1.0, L.LAND + 0.75)], py - 0.4, py + 0.4, HULL).name)
        boats.append(Y.front(f"sail{i}", [(px, L.LAND + 0.8), (px + s * 0.95, L.LAND + 1.0), (px, L.LAND + 3.0)], py - 0.05, py + 0.05, SAIL).name)
    L.friends((0, 60, L.LAND))
    every = names + boats
    return {"every": boats, "over": every, "bare": every, "out": {"curve": "y^2 = x^3 - x", "partsOfTheShore": 2, "boats": 3, "boatsAt": [[int(x), int(y)] for x, y in P]}}


if __name__ == "__main__":
    L.run(NAME, build, fade=[(625, 580)])
