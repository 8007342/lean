"""Block-out for the hero of `prime-polynomial`: the values of n*n + 1 as milestones along a lane, golden if the value is prime.

    blender-python lean/art/tools/blockout_prime_polynomial.py OUT_DIR [--draft]

The stones are n = 0, 1, 2, ... At n = 1 the value is v = 2. The steps are v * v = 4 long: the stones 1, 5, 9, ... have a teal stripe, and the factor 2
is in all their values. The rope is one step long and has a knot for each gap between two stones.
"""
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import bpy  # noqa: E402
from mathutils import Vector  # noqa: E402
import blockout_classics as C  # noqa: E402
import courtyard as Y  # noqa: E402
import figures as F  # noqa: E402
import hero  # noqa: E402
import scene as S  # noqa: E402

NAME, D, COUNT, X0, Y0 = "prime-polynomial", 0.385, 17, -2.05, -0.85
ALONG = Vector((0.905, 0.425, 0)).normalized()
CHALK, GOLD, TEAL = (0.93, 0.92, 0.87), (1.0, 0.78, 0.24), (0.10, 0.50, 0.48)


def prime(m):
    return m > 1 and all(m % d for d in range(2, int(m ** 0.5) + 1))


def check_numbers():
    value = [n * n + 1 for n in range(COUNT)]
    glow = [n for n in range(COUNT) if prime(value[n])]
    v = value[1]
    stripe = list(range(1, COUNT, v * v))
    assert v == 2 and glow == [1, 2, 4, 6, 10, 14, 16] and stripe == [1, 5, 9, 13]
    assert all(value[n] % v == 0 for n in stripe) and [n for n in stripe if n in glow] == [1]
    return value, glow, stripe


def height(s):
    """The hill along the lane: it rises, has its top near stone 12, and goes down behind."""
    return 1.15 * math.exp(-((s - 12.2 * D) / (6.2 * D)) ** 2)


def at(n, side=0.0, z=0.0):
    s = n * D
    p = Vector((X0, Y0, 0)) + ALONG * s + Vector((-ALONG.y, ALONG.x, 0)) * side
    return Vector((p.x, p.y, height(s) + z))


def build():
    value, glow, stripe = check_numbers()
    C.start(False)
    N, M = 70, 24
    s0, s1, t0, t1 = -3.5, 10.5, -5.0, 7.0

    def sheet(name, a, b, color, up=0.0, m=M):
        v = [tuple(at((s0 + (s1 - s0) * i / N) / D, a + (b - a) * j / m, up)) for i in range(N + 1) for j in range(m + 1)]
        o = Y.mesh(name, v, [(i * (m + 1) + j, (i + 1) * (m + 1) + j, (i + 1) * (m + 1) + j + 1, i * (m + 1) + j + 1) for i in range(N) for j in range(m)], color)
        for p in o.data.polygons:
            p.use_smooth = True
    sheet("hill", t0, t1, (0.58, 0.70, 0.40))
    sheet("lane", -0.62, 0.62, (0.82, 0.74, 0.58), 0.008, 2)
    for k in range(-6, 26):                                 # low hedges on both sides
        for side in (-0.98, 1.0):
            if side < 0 and k > 13:
                continue
            p = at(k * 0.95, side, 0.06)
            S.sphere(f"hedge{k}{side}", p, (0.27, 0.17, 0.15), C.GREEN_D if k % 2 else C.GREEN)
    names = []
    tilt = math.degrees(math.atan2(ALONG.y, ALONG.x))
    for n in range(COUNT):
        p = at(n, 0.0)
        S.box(f"stone{n}", p + Vector((0, 0, 0.13)), (0.17, 0.11, 0.30), GOLD if n in glow else CHALK, rot=(0, 0, tilt * 0.45), bevel=0.035)
        names.append(f"stone{n}")
        if n in stripe:
            S.box(f"stripe{n}", p + Vector((0, 0, 0.19)), (0.178, 0.118, 0.062), TEAL, rot=(0, 0, tilt * 0.45), bevel=0.012)
            names.append(f"stripe{n}")
    # the rope lies in front of the stones, from the first striped stone to the second
    a, b, off = 1, 5, -0.13
    pts = [at(a + (b - a) * i / 8, off, 0.085 - 0.025 * (i % 8 > 0)) for i in range(9)]
    C.tube("rope", pts, 0.012, (0.62, 0.42, 0.24))
    knots = []
    for i in range(5):
        S.sphere(f"knot{i}", at(a + i, off, 0.085 - 0.025 * (0 < i < 4)), (0.03,) * 3, (0.50, 0.30, 0.16))
        knots.append(f"knot{i}")
    p = at(0.35, 0.36)
    C.tla(p, 1.05, facing=12, tail=66)
    body = bpy.data.objects["tla-body"]
    F.ring("scarf", body, (0, -0.02, 0.715), 0.135, 0.042, (0.80, 0.86, 0.90))
    F.rod("scarf-end", body, (0.08, 0.02, 0.72), (0.36, 0.10, 0.66), 0.04, 0.05, (0.80, 0.86, 0.90))
    Y.look_down(-6)
    print("hands left", Y.reach(1, at(a, off + 0.02, 0.16)))
    q = at(5.45, 0.30)
    C.mac(q, 0.56, facing=-10, aim_r=(70, 10, 0), aim_l=(96, 40, 0))
    h = Y.world("mac-hand_l")
    S.capsule("brush", h + Vector((-0.01, 0, -0.04)), h + Vector((0.05, -0.03, 0.14)), 0.012, (0.60, 0.42, 0.26))
    S.box("brush-head", h + Vector((0.062, -0.036, 0.18)), (0.085, 0.03, 0.07), TEAL, rot=(0, 15, 0), bevel=0.006)
    every = names + knots
    far = {n: 0.0 for n in names if int("".join(c for c in n if c.isdigit())) > 12}
    return {"every": every, "over": every + ["rope"], "bare": every + ["rope"], "least": {**far, "stripe1": 0.5, "stripe5": 0.5, **{k: 0.4 for k in knots}},
            "out": {"polynomial": "n*n + 1", "values": value, "golden": glow, "striped": stripe, "ropeFromTo": [a, b], "knots": 5}}


if __name__ == "__main__":
    hero.run(NAME, build, ((-0.33, -5.4, 2.9), (-0.33, 0.05, 0.48), 38), (-0.45, -0.45, 0.77))
