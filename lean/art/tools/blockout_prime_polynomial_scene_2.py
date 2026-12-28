"""Block-out for scene-2 of `prime-polynomial`: a value that is a product b * c makes a rectangle with more than one row.

The polynomial is n^2 + 1. At n = 4 the value is 17, a prime: one row. At n = 5 it is 26 = 2 * 13: two full rows (composite_of_two).

    blender-python lean/art/tools/blockout_prime_polynomial_scene_2.py OUT_DIR [--draft]
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import bpy  # noqa: E402,F401  (before mathutils)
import blockout_classics as C  # noqa: E402
import courtyard as Y  # noqa: E402
import hero  # noqa: E402
import scene as S  # noqa: E402

NAME, U = "prime-polynomial-scene-2", 0.162
TEAL, WOOD, FLOOR = (0.16, 0.58, 0.55), (0.66, 0.47, 0.29), (0.42, 0.29, 0.19)


def rows(v):
    """The most rows of equal length that are longer than one tile and not longer than they are many."""
    return max(b for b in range(1, v + 1) if v % b == 0 and b * b <= v)


def tray(name, y, r, c):
    w, h = c * U, r * U
    base = [S.box(f"{name}-floor", (0, y, 0.012), (w + 0.02, h + 0.02, 0.024), FLOOR, bevel=0).name]
    for s in (-1, 1):
        base.append(S.box(f"{name}-x{s}", (s * (w / 2 + 0.028), y, 0.03), (0.04, h + 0.096, 0.06), WOOD, bevel=0.006).name)
        base.append(S.box(f"{name}-y{s}", (0, y + s * (h / 2 + 0.028), 0.03), (w + 0.096, 0.04, 0.06), WOOD, bevel=0.006).name)
    tiles = [S.box(f"{name}{i}-{j}", ((j - (c - 1) / 2) * U, y + ((r - 1) / 2 - i) * U, 0.036), (U - 0.022, U - 0.022, 0.026), TEAL, bevel=0.005).name for i in range(r) for j in range(c)]
    return base, tiles


def build():
    a, b = 4 * 4 + 1, 5 * 5 + 1
    assert (a, b) == (17, 26) and rows(a) == 1 and rows(b) == 2 and all(p % d for p in (2, 13, 17) for d in range(2, p)), "17 is a prime; 26 is the product of two different primes"
    C.start(False)
    Y.ground((0.50, 0.66, 0.38))
    base1, one = tray("prime", 0.20, 1, a)
    base2, two = tray("product", -0.42, rows(b), b // rows(b))
    assert len(one) == 17 and len(two) == 26
    C.mac((-1.30, 1.12, 0), 0.60, facing=22, aim_r=(20, 14, 0), aim_l=(20, 14, 0), mood="curious")
    C.tla((1.40, 1.06, 0), 0.92, facing=-24)
    Y.tail_out(1)
    Y.look_down(-6)
    every = one + two
    return {"every": every, "over": every + base1 + base2, "bare": every + base1 + base2, "gap": 40, "least": {n: 0.9 for n in every},
            "out": {"polynomial": "n^2 + 1", "at": [4, 5], "values": [a, b], "rows": [rows(a), rows(b)]}}


if __name__ == "__main__":
    hero.run(NAME, build, ((0.0, -2.75, 3.60), (0.0, 0.28, 0.05), 38, False), (-0.4, -0.4, 0.85), size=hero.SCENE)
