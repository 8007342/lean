"""Block-out for scene-1 of `bonse`: ten pots and six golden pebbles, step 4 of the page for n = 10.

Pot k stands for the number 210 k - 1, a pebble for one of the primes 11, 13, 17, 19, 23, 29. The program divides: a pebble lies in the pot of the
number that its prime divides, and beside the row if there is none.

    blender-python lean/art/tools/blockout_bonse_scene_1.py OUT_DIR [--draft]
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

NAME, STEP, R, X0, Y0, TOP = "bonse-scene-1", 0.37, 0.145, -1.72, 0.0, 0.16
GOLD, CLAY, CLAY2, STONE = (0.96, 0.74, 0.24), (0.72, 0.52, 0.40), (0.66, 0.47, 0.37), (0.62, 0.64, 0.68)


def lie():
    """{prime: pot from 1 to 10, or 0}"""
    primes = [p for p in range(11, 30) if all(p % d for d in range(2, p))]
    assert primes == [11, 13, 17, 19, 23, 29] and 2 * 3 * 5 * 7 == 210
    out = {}
    for p in primes:
        hit = [k for k in range(1, 11) if (210 * k - 1) % p == 0]
        assert len(hit) <= 1, "each prime divides at most one of the ten numbers"
        out[p] = hit[0] if hit else 0
    in_pot = [list(out.values()).count(k) for k in range(1, 11)]
    assert in_pot == [2, 0, 1, 0, 0, 0, 1, 1, 0, 0] and list(out.values()).count(0) == 1
    return out, in_pot


def build():
    out, in_pot = lie()
    C.start(False)
    S.box("hilltop", (0, 1.2, -0.25), (16, 7, 0.5), (0.58, 0.68, 0.42), bevel=0.12)
    for i, (x, r) in enumerate(((-6, 6.0), (2.5, 8.0), (10, 6.5))):
        S.sphere(f"far{i}", (x, 17, -5.2), (r, 3, 3.6), ((0.62, 0.74, 0.62), (0.68, 0.78, 0.68), (0.60, 0.72, 0.62))[i])
    S.box("flat-stone", (0.02, 0.06, TOP / 2), (4.05, 0.95, TOP), STONE, bevel=0.04)
    pots, pebbles, done = [], [], {}
    for k in range(1, 11):
        x = X0 + STEP * (k - 1)
        Y.lathe(f"pot{k}", (x, Y0, TOP), [(0, 0), (0.095, 0), (R, 0.10), (R + 0.004, 0.13), (R - 0.018, 0.13), (0.10, 0.035), (0, 0.030)], CLAY if k % 2 else CLAY2, 40)
        pots.append(f"pot{k}")
    for p, k in out.items():
        n = in_pot[k - 1] if k else 1
        i = done.get(k, 0)
        done[k] = i + 1
        x = X0 + STEP * (k - 1) + (0 if n == 1 else (i - 0.5) * 0.105) if k else X0 + 3.6 * STEP
        y, z = (Y0 + 0.015, TOP + 0.085) if k else (Y0 - 0.27, TOP + 0.05)
        S.sphere(f"pebble{p}", (x, y, z), (0.050, 0.050, 0.045), GOLD)
        pebbles.append(f"pebble{p}")
    x5 = X0 + 4 * STEP                                      # Mācron stands behind the row and looks into the fifth pot, which is empty
    assert in_pot[4] == 0
    C.mac((x5 + 0.02, 0.36, TOP), 0.60, facing=4, aim_r=(44, 30, 0), aim_l=(44, 30, 0), mood="curious")
    bpy.data.objects["mac-head"].rotation_euler.x += math.radians(16)
    every = pots + pebbles
    return {"every": every, "least": {"pebble" + str(p): 0.45 for p in out}, "out": {"pots": 10, "pebbles": 6, "inThePots": in_pot, "beside": 1, "emptyPots": in_pot.count(0), "whichPrimeLiesWhere": out}}


if __name__ == "__main__":
    C.SKY = (0.90, 0.93, 0.92)
    hero.run(NAME, build, ((0.0, -3.3, 2.15), (0.0, 0.12, 0.40), 32), (-0.6, -0.4, 0.7), size=hero.SCENE)
