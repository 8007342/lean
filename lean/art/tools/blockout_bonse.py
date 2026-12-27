"""Block-out for the hero of `bonse`: six pairs of stone piles, the product of the first primes against the square of the next one.

    blender-python lean/art/tools/blockout_bonse.py OUT_DIR [--draft]

The piles are exact, with logarithms. A slab for the prime p is ln p thick, so a pile of slabs is as high as the logarithm of the product of its
primes. The dark pile n has one slab for each of the first n primes. The pale pile n has two slabs for the next prime. The higher pile is the larger number.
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

NAME, U, GAP, W, X0, Y0 = "bonse", 0.225, 0.80, 0.27, -2.12, 0.55
DARK, DARK2, PALE, PALE2, GOLD = (0.30, 0.34, 0.41), (0.37, 0.41, 0.48), (0.90, 0.87, 0.78), (0.84, 0.80, 0.70), (0.96, 0.74, 0.24)
PRIMES = [2, 3, 5, 7, 11, 13, 17]


def check_numbers():
    pairs = [(math.prod(PRIMES[:n]), PRIMES[n] ** 2) for n in range(1, 7)]
    assert pairs == [(2, 9), (6, 25), (30, 49), (210, 121), (2310, 169), (30030, 289)]
    assert [a > b for a, b in pairs] == [False] * 3 + [True] * 3
    beads = [m for m in range(2, 30) if math.gcd(m, 30) == 1]
    assert beads == [7, 11, 13, 17, 19, 23, 29] and all(all(m % d for d in range(2, m)) for m in beads)
    return pairs, beads


def pile(name, x, primes, colors):
    z, names = 0.0, []
    for i, p in enumerate(primes):
        h = U * math.log(p)
        S.box(f"{name}-{i}", (x + 0.006 * (-1) ** i, Y0, z + h / 2), (W, 0.30, h - 0.008), colors[i % 2], bevel=0.018)
        names.append(f"{name}-{i}")
        z += h
    return names, z


def build():
    pairs, beads = check_numbers()
    C.start(False)
    S.box("hilltop", (0, -1.2, -0.25), (14, 5.6, 0.5), (0.58, 0.68, 0.42), bevel=0.12)
    for i, (x, r) in enumerate(((-7, 6.0), (1.5, 8.0), (10, 6.5))):
        S.sphere(f"far{i}", (x, 17, -5.6), (r, 3, 3.6), ((0.62, 0.74, 0.62), (0.68, 0.78, 0.68), (0.60, 0.72, 0.62))[i])
    names, top = [], []
    for n in range(1, 7):
        x = X0 + GAP * (n - 1)
        a, h = pile(f"dark{n}", x + W / 2 + 0.01, PRIMES[:n], (DARK, DARK2))
        b, k = pile(f"pale{n}", x - W / 2 - 0.01, [PRIMES[n]] * 2, (PALE, PALE2))
        assert abs(h - U * math.log(pairs[n - 1][0])) < 1e-9 and abs(k - U * math.log(pairs[n - 1][1])) < 1e-9
        names += a + b
        top.append((x, k, h))
    x4 = X0 + 3 * GAP
    C.tla((x4 + 0.05, -1.78, 0), 0.80, facing=4, aim_r=(62, 26, 0), aim_l=(62, 26, 0), tail=-66)
    Y.look_down(-6)
    body = bpy.data.objects["tla-body"]
    for s in (-1, 1):                                       # a short rain cape, folded back over the shoulders
        F.blob(f"cape{s}", body, (s * 0.17, 0.05, 0.60), (0.085, 0.13, 0.17), (0.42, 0.40, 0.22))
    F.ring("cape-collar", body, (0, 0, 0.715), 0.115, 0.03, (0.42, 0.40, 0.22))
    a, b = Y.world("tla-hand-1"), Y.world("tla-hand1")      # the string hangs between his hands
    pts = [a.lerp(b, i / 8) + Vector((0, -0.05, -0.13 * (1 - (i / 4 - 1) ** 2))) for i in range(9)]
    C.tube("string", pts, 0.005, (0.45, 0.30, 0.18))
    for i in range(7):
        S.sphere(f"bead{i}", pts[i + 1], (0.03,) * 3, GOLD)
    C.mac((X0 + 4.62 * GAP, -0.95, 0), 0.50, facing=-14, aim_r=(100, 6, 0), aim_l=(100, 6, 0))
    hands = (Y.world("mac-hand_l") + Y.world("mac-hand_r")) / 2
    S.box("lifted", hands + Vector((0, -0.05, 0.05)), (0.29, 0.20, 0.075), DARK2, rot=(0, 0, -14), bevel=0.015)
    every = names + [f"bead{i}" for i in range(7)]
    return {"every": every, "over": every + ["string"], "bare": every + ["string"], "least": {"dark6-5": 0.0, "dark6-4": 0.3, **{f"{c}{n}-0": 0.3 for c in ("dark", "pale") for n in range(1, 7)}},
            "out": {"pairs": pairs, "beads": beads, "heights": [[round(k, 4), round(h, 4)] for _, k, h in top]}}


def after():
    n = 6
    x = X0 + GAP * 5
    y5, y6 = (hero.on_picture((x, Y0 - 0.15, U * math.log(v)))[1] for v in (289, 30030))
    d5 = hero.on_picture((X0 + GAP * 4, Y0 - 0.15, U * math.log(2310)))[1]
    print("tops", y5, d5, y6)
    assert y5 < 0.99 and d5 < 0.99 and y6 > 1.0, "only the last dark pile leaves the picture"
    return {"theLastDarkPileLeavesThePicture": True}


if __name__ == "__main__":
    hero.run(NAME, build, ((-0.05, -5.6, 3.0), (-0.05, 0.3, 0.27), 39), (-0.6, -0.4, 0.7), after)
