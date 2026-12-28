"""Block-out for scene-2 of `anning-erdos`: one pair of differences leaves a line of points, and only a point that lies on its own ring counts.

The pegs are A = (0, 0), B = (3, 0) and C = (0, 4), the pair is k = 1 and m = 2. A point P at the distance r from A, r - 1 from B and r - 2 from C is
at ((4 + r)/3, (3 + r)/2), and |P| = r gives a quadratic equation for r (quadratic in Anning/Bound.lean). The ring for r has the radius r.

    blender-python lean/art/tools/blockout_anning_erdos_scene_2.py OUT_DIR [--draft]
"""
from fractions import Fraction as Q
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import bpy  # noqa: E402,F401  (before mathutils)
from mathutils import Vector  # noqa: E402
import blockout_classics as C  # noqa: E402
import courtyard as Y  # noqa: E402
import hero  # noqa: E402
import scene as S  # noqa: E402

import blockout_anning_erdos as E  # noqa: E402

NAME, U, X0, Y0, RADII, R = "anning-erdos-scene-2", 0.235, -0.42, -0.72, (3, 4, 5, 6, 7), 0.050
PEGS, K, M = {"A": (0, 0), "B": (3, 0), "C": (0, 4)}, 1, 2
COLOUR = {3: (0.26, 0.42, 0.74), 4: (0.16, 0.56, 0.50), 5: (0.86, 0.26, 0.20), 6: (0.94, 0.66, 0.16), 7: (0.54, 0.32, 0.66)}


def point(r):
    return Q(4 + r, 3), Q(3 + r, 2)


def check_numbers():
    b, c = PEGS["B"][0], PEGS["C"][1]
    for r in RADII:                                         # the two linear equations: 2 P.B = |B|^2 - k^2 + 2 k r, and the same for C
        x, y = point(r)
        assert 2 * x * b == b * b - K * K + 2 * K * r and 2 * y * c == c * c - M * M + 2 * M * r
    f = lambda r: point(r)[0] ** 2 + point(r)[1] ** 2 - r * r
    c0, two_a = f(0), f(1) + f(-1) - 2 * f(0)               # the equation, worked out from three values
    a2, a1, a0 = (-36 * v for v in (two_a / 2, (f(1) - f(-1)) / 2, c0))
    assert (a2, a1, a0) == (23, -86, -145)
    root = math.isqrt(int(a1 * a1 - 4 * a2 * a0))
    assert root ** 2 == a1 * a1 - 4 * a2 * a0
    sol = [(-a1 + root) / (2 * a2), (-a1 - root) / (2 * a2)]
    assert sol == [5, Q(-29, 23)] and [r for r in RADII if f(r) == 0] == [5]
    p = point(5)
    assert p == (3, 4) and [math.dist(p, q) for q in PEGS.values()] == [5, 4, 3]
    return sol


def at(p, z=0.0):
    return Vector((X0 + float(p[0]) * U, Y0 + float(p[1]) * U, z))


def ring(name, r, color, half=0.013, z=0.012, n=180):
    """A flat ring of coloured sand."""
    v = [at(((r + s * half / U) * math.cos(2 * math.pi * i / n), (r + s * half / U) * math.sin(2 * math.pi * i / n)), z) for i in range(n) for s in (-1, 1)]
    return Y.mesh(name, v, [(2 * i, 2 * i + 1, 2 * ((i + 1) % n) + 1, 2 * ((i + 1) % n)) for i in range(n)], color)


def build():
    sol = check_numbers()
    C.start(False)
    Y.ground(E.GRAVEL)
    S.box("base", (0, 3.2, 0.25), (14, 0.2, 0.5), (0.88, 0.80, 0.68), bevel=0.01)
    rings = [ring(f"ring{r}", r, COLOUR[r]).name for r in RADII]
    pegs = [Y.lathe(f"peg{k}", at(p), [(0.0, 0.0), (0.034, 0.0), (0.032, 0.07), (0.044, 0.08), (0.044, 0.10), (0.03, 0.108), (0.0, 0.11)], E.WOOD, 24).name for k, p in PEGS.items()]
    P = list(PEGS.values())
    cords = [S.capsule(f"string{i}", at(P[i], 0.045), at(P[(i + 1) % 3], 0.045), 0.0095, (0.36, 0.24, 0.16)).name for i in range(3)]
    beads, glints = [], []
    for r in RADII:
        p = at(point(r), R * 0.92)
        beads.append(S.sphere(f"bead{r}", p, (R,) * 3, tuple(min(1, 1.12 * c + 0.04) for c in COLOUR[r])).name)
        glints.append(S.sphere(f"glint{r}", p + Vector((-0.016, -0.018, 0.041)), (0.011, 0.009, 0.007), (1, 1, 0.97)).name)
        off = abs(math.hypot(*map(float, point(r))) - r)
        assert (off < 1e-12) == (r == 5) and (r == 5 or off * U > R + 0.013), "only the bead for 5 touches its own ring"
    C.mac((-1.66, 1.10, 0), 0.60, facing=26, aim_r=(20, 14, 0), aim_l=(20, 14, 0), mood="curious")
    C.tla((1.46, 0.94, 0), 0.94, facing=-24)
    Y.tail_out(1)
    Y.dress(E.INDIGO)
    Y.look_down(-6)
    every = beads + pegs + rings + cords
    return {"every": every, "over": every + glints, "bare": every + glints, "gap": 40, "least": {n: 0.85 for n in beads},
            "out": {"pegs": PEGS, "pair": [K, M], "beads": {r: [str(v) for v in point(r)] for r in RADII}, "solutions": [str(s) for s in sol], "onItsOwnRing": [5]}}


if __name__ == "__main__":
    hero.run(NAME, build, ((0.0, -2.75, 3.60), (0.0, 0.28, 0.05), 38, False), (-0.55, -0.3, 0.8), size=hero.SCENE)
