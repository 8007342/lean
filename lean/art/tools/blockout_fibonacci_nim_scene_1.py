"""Block-out for scene-1 of `fibonacci-nim`: after the first move, 1 coin of 12, the next group is too large.

The other player may take at most twice as many coins as were just taken, so at most 2. The rake is as wide as two coins, and the smallest group has 3.

    blender-python lean/art/tools/blockout_fibonacci_nim_scene_1.py OUT_DIR [--draft]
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

import blockout_fibonacci_nim as N  # noqa: E402

NAME, TOP, R, STEP = "fibonacci-nim-scene-1", 0.42, 0.105, 0.265


def coin(name, x, y):
    Y.lathe(name, (x, y, TOP), [(0.0, 0.0), (R, 0.0), (R, 0.030), (0.83 * R, 0.030), (0.80 * R, 0.022), (0.0, 0.022)], N.GOLD, 48)
    return name


def build():
    parts = N.split(12)
    assert parts == [8, 3, 1] and N.split(12 - parts[-1]) == [8, 3]
    taken = parts[-1]
    limit = 2 * taken
    assert limit == 2 < parts[-2], "the other player cannot take the next group"
    C.start(False)
    Y.ground(N.MOSS)
    Y.wall(3.1, (0.92, 0.86, 0.74), (0.66, 0.50, 0.38), h=2.2)
    S.cyl("table", (0.0, 0.05, TOP - 0.05), 1.32, 0.1, N.STONE, verts=128)
    S.cyl("table-foot", (0.0, 0.05, 0.16), 0.42, 0.32, N.STONE_D)
    C.tube("trunk", [(-1.75, 1.95, -0.1), (-1.7, 2.0, 0.7), (-1.82, 2.05, 1.5), (-1.7, 2.1, 2.6)], 0.23, N.WALNUT, [1.35, 1, 0.9, 0.8])
    coins, y3 = [], -0.42
    x3 = [-0.27 + STEP * i for i in range(3)]
    coins += [coin(f"coin3-{i}", x, y3) for i, x in enumerate(x3)]
    coins += [coin(f"coin8-{i}", -0.40 + STEP * (i % 4), 0.18 + STEP * (i // 4)) for i in range(8)]
    C.torus("empty-place", (0.80, -0.30, TOP + 0.001), R, 0.006, (0.60, 0.56, 0.48))           # where the single coin lay
    x0, x1 = x3[0] - R, x3[1] + R                           # exactly as wide as two coins of the group
    m = Vector(((x0 + x1) / 2, y3 - R - 0.105, TOP + 0.022))
    S.box("rake", m, (x1 - x0, 0.035, 0.044), (0.62, 0.42, 0.25), bevel=0.006)
    assert x1 < x3[2] - R, "it does not reach the third coin"
    C.mac((-0.90, -0.60, TOP), 0.50, facing=30, aim_r=(18, 14, 0), mood="puzzled")
    print("mac hand", Y.reach(1, (-0.66, -0.76, TOP + 0.15), "mac"))
    S.capsule("rake-stick", Y.world("mac-hand_l"), m + Vector((-0.12, -0.02, 0.0)), 0.012, (0.70, 0.50, 0.30))
    C.tla((0.74, 1.42, 0), 1.24, facing=-14, tail=-66)
    Y.waistcoat((0.47, 0.31, 0.20), (0.60, 0.42, 0.28))
    Y.look_down(-8)
    every = coins + ["rake", "empty-place"]
    return {"every": every, "over": every + ["rake-stick"], "bare": every + ["rake-stick"], "held": [(1, "mac")], "least": {n: 0.9 for n in coins},
            "out": {"coins": len(coins), "groups": [8, 3], "taken": taken, "rakeInCoins": limit}}


if __name__ == "__main__":
    C.SKY = (0.80, 0.88, 0.84)
    hero.run(NAME, build, ((0.0, -3.3, 2.65), (0.0, 0.24, 0.50), 37), (-0.35, -0.6, 0.8), size=hero.SCENE)
