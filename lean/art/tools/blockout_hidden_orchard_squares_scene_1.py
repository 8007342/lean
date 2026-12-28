"""Block-out for scene-1 of `hidden-orchard-squares`: four trees in a square, and every tree gets its own prime.

The primes are those of the page for k = 2, and a tag has as many corners as its prime: 2 (a lens) for (x, y), 3 for (x, y + 1), 5 for (x + 1, y) and
7 for (x + 1, y + 1). x goes to the right, and y goes away from the viewer.

    blender-python lean/art/tools/blockout_hidden_orchard_squares_scene_1.py OUT_DIR [--draft]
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
import hero  # noqa: E402
import scene as S  # noqa: E402
import random  # noqa: E402

NAME, STEP, GOLD = "hidden-orchard-squares-scene-1", 1.18, (0.97, 0.76, 0.28)
PRIME = {(0, 0): 2, (0, 1): 3, (1, 0): 5, (1, 1): 7}


def yard(ground=(0.87, 0.75, 0.55)):
    S.box("ground", (0, 1.0, -0.05), (30, 14, 0.1), ground, bevel=0)
    S.box("wall", (0, 2.9, 0.6), (30, 0.2, 1.2), (0.93, 0.84, 0.68), bevel=0)
    S.box("wall-foot", (0, 2.86, 0.09), (30, 0.2, 0.18), (0.80, 0.52, 0.36), bevel=0)


def outline(p, r):
    """The corners of a tag with p corners, a corner above; for p = 2 a lens."""
    if p == 2:
        R = 1.25 * r                        # two arcs that meet in a corner above and one below
        a = math.asin(1.1 * r / R)
        right = [(R * math.cos(t) - R * math.cos(a), R * math.sin(t)) for t in [-a + 2 * a * i / 16 for i in range(17)]]
        return right + [(-x, z) for x, z in right[::-1][1:-1]]
    return [(r * math.cos(math.pi / 2 + 2 * math.pi * i / p), r * math.sin(math.pi / 2 + 2 * math.pi * i / p)) for i in range(p)]


def tree(name, x, y, seed, clear=0):
    """clear: 1 or -1, no low branch to the right or to the left, where the tag of the tree behind is seen."""
    rnd = random.Random(seed)
    S.pot(name + "-pot", x, y, 0, 0.17, 0.25)
    C.tube(name + "-trunk", [(x, y, 0.22), (x + 0.012, y, 0.7), (x, y, 1.18)], 0.019, (0.42, 0.30, 0.22), [1, 0.9, 0.5])
    for i in range(9):
        z, a, ln = 0.72 + 0.05 * i, 2.4 * i + rnd.uniform(-0.3, 0.3), 0.30 - 0.018 * i
        if clear and i < 6 and clear * math.cos(a) > -0.25:
            continue
        C.tube(f"{name}-twig{i}", [(x, y, z), (x + 0.6 * ln * math.cos(a), y + 0.6 * ln * math.sin(a), z + 0.09), (x + ln * math.cos(a), y + ln * math.sin(a), z + 0.24)], 0.009, (0.42, 0.30, 0.22), [1, 0.8, 0.4])


def build():
    ps = list(PRIME.values())
    assert sorted(ps) == [2, 3, 5, 7]
    # the place of the page: 2 and 3 divide x, 5 and 7 divide x + 1; 2 and 5 divide y, 3 and 7 divide y + 1
    x, y = 174, 20
    assert all((x + i) % p == 0 and (y + j) % p == 0 for (i, j), p in PRIME.items())
    C.start(False)
    yard((0.80, 0.74, 0.62))
    tags = []
    for (i, j), p in PRIME.items():
        tx, ty = (i - 0.5) * STEP, -0.55 + j * STEP
        tree(f"tree{p}", tx, ty, p, clear=(1 if tx < 0 else -1) if j == 0 else 0)
        z = 0.56
        Y.front(f"tag{p}", [(tx + a, z + b) for a, b in outline(p, 0.125)], ty - 0.050, ty - 0.032, GOLD)
        C.tube(f"string{p}", [(tx - 0.004, ty - 0.041, z + 0.12), (tx - 0.02, ty - 0.03, z + 0.19), (tx + 0.004, ty - 0.02, z + 0.24)], 0.005, (0.95, 0.93, 0.86))
        tags += [f"tag{p}", f"string{p}"]
    C.mac((0.98, -0.78, 0), 0.62, facing=-38, aim_l=(18, 14, 0), mood="happy")
    print("mac hand", Y.reach(-1, (0.5 * STEP + 0.125, -0.60, 0.56), "mac"))
    C.tla((-1.52, -0.45, 0), 1.10, facing=42, tail=-66)        # he looks along the front row
    C.torus("scarf", (-1.52, -0.45, 0.655), 0.13, 0.035, (0.42, 0.52, 0.28))     # a moss green scarf
    every = tags
    return {"every": every, "over": every, "bare": every, "held": [(-1, "mac")], "least": {n: 0.3 if "string" in n else 0.99 for n in every},
            "out": {"trees": 4, "tags": 4, "cornersOfTheTags": {f"{i},{j}": p for (i, j), p in PRIME.items()}}}


if __name__ == "__main__":
    C.SKY = (0.78, 0.88, 0.95)
    hero.run(NAME, build, ((0.0, -4.3, 2.0), (-0.20, 0.1, 0.60), 36), (-0.6, -0.4, 0.7), size=hero.SCENE)
