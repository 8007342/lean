"""Block-out for scene-1 of `p-in-np`: a small bead frame inside the frame of a larger one.

    blender-python lean/art/tools/blockout_p_in_np_scene_1.py OUT_DIR [--draft]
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

import postroom as R  # noqa: E402

NAME, X0, X1, YF = "p-in-np-scene-1", -0.78, 0.50, -0.10
IN = (-0.20, 0.38, 0.10, 0.47)                              # the small frame: left, right, below and above, over the desk
TOP = 0.98


def frame(name, x0, x1, z0, z1, y, t, color):
    out = []
    for n, (x, z, a, b) in enumerate(((x0, (z0 + z1) / 2, t, z1 - z0 + t), (x1, (z0 + z1) / 2, t, z1 - z0 + t), ((x0 + x1) / 2, z0, x1 - x0, t), ((x0 + x1) / 2, z1, x1 - x0, t))):
        S.box(f"{name}{n}", (x, y, z), (a, 0.07, b), color, bevel=0.008)
        out.append(f"{name}{n}")
    return out


def wire(name, x0, x1, z, y, left, n, r, colors):
    S.capsule(f"{name}-wire", (x0, y, z), (x1, y, z), 0.12 * r, (0.45, 0.42, 0.40))
    out = [f"{name}-wire"]
    for i in range(n):
        x = x0 + r * 1.5 + 2.1 * r * i if i < left else x1 - r * 1.5 - 2.1 * r * (n - 1 - i)
        S.sphere(f"{name}-{i}", (x, y, z), (r, r, r * 1.05), colors[i % 2])
        out.append(f"{name}-{i}")
    return out


def build():
    C.start(False)
    R.room((0.60, 0.62, 0.48), (0.46, 0.36, 0.27))
    h = R.desk("desk", 0.0, 0.0, 2.8, 1.0, 0.70, (0.50, 0.52, 0.32))
    assert X0 < IN[0] < IN[1] < X1 and 0 < IN[2] < IN[3] < TOP - 0.2, "one frame is fully inside the other"
    big = frame("big", X0, X1, h + 0.025, h + TOP, YF, 0.055, R.WOOD_D)
    for k, (z, left) in enumerate(((0.84, 4), (0.70, 1), (0.56, 5))):
        big += wire(f"bw{k}", X0, X1, h + z, YF, left, 7, 0.058, ((0.84, 0.64, 0.28), (0.78, 0.56, 0.24)))
    small = frame("small", IN[0], IN[1], h + IN[2], h + IN[3], YF, 0.03, (0.16, 0.48, 0.46))
    for k, left in enumerate((2, 4, 1)):
        small += wire(f"sw{k}", IN[0], IN[1], h + IN[2] + 0.09 + 0.105 * k, YF, left, 6, 0.034, ((0.80, 0.36, 0.22), (0.72, 0.30, 0.18)))
    C.mac((-0.50, 0.14, h), 0.44, facing=14, aim_r=(20, 14, 0), aim_l=(70, 10, 0))      # behind the big frame; his arm goes through its opening
    print("mac hand", Y.reach(1, (IN[0] - 0.02, YF, h + 0.25), "mac"))
    C.tla((1.20, 0.62, 0), 1.20, facing=-16, tail=66)
    Y.look_down(-2)
    every = big + small
    return {"every": every, "least": {n: 0.2 if n.endswith("wire") else 0.6 for n in every}, "out": {"frames": 2, "beadsOfTheLarge": 21, "beadsOfTheSmall": 18}}


if __name__ == "__main__":
    hero.run(NAME, build, ((0.24, -3.3, 1.75), (0.24, 0.1, 1.10), 41), (-0.3, -0.5, 0.8), size=hero.SCENE)
