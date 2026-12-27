"""Block-out for scene-1 of `reduction-to-p`: a strip with three groups of two holes under the punch.

    blender-python lean/art/tools/blockout_reduction_to_p_scene_1.py OUT_DIR [--draft]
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

NAME, GROUPS, EACH = "reduction-to-p-scene-1", 3, 2


def build():
    C.start(False)
    R.room((0.52, 0.66, 0.66), (0.50, 0.44, 0.38))
    top = R.desk("desk", 0.0, 0.0, 2.6, 1.0, 0.70)
    x0, x1, y, w = -0.62, 0.62, -0.20, 0.19
    S.box("strip", ((x0 + x1) / 2, y, top + 0.005), (x1 - x0, w, 0.008), R.PAPER, bevel=0)
    holes, step = [], 0.31
    for g in range(GROUPS):
        for k in range(EACH):
            x = x0 + 0.17 + step * g + 0.068 * k
            S.cyl(f"hole{g}{k}", (x, y + (0.0, 0.0)[k], top + 0.0105), 0.022, 0.003, (0.20, 0.30, 0.32), verts=32)
            holes.append(f"hole{g}{k}")
    last = x0 + 0.17 + step * (GROUPS - 1) + 0.034
    S.box("punch-foot", (last, y + 0.21, top + 0.03), (0.22, 0.13, 0.06), R.BRASS, bevel=0.012)          # the brass punch stands behind the strip
    S.box("punch-post", (last, y + 0.23, top + 0.17), (0.07, 0.06, 0.28), R.BRASS, bevel=0.012)
    S.box("punch-arm", (last, y + 0.14, top + 0.30), (0.09, 0.26, 0.05), R.BRASS, bevel=0.012)
    for k in range(EACH):                                   # two pins, lifted, exactly over the two last holes
        S.capsule(f"pin{k}", (last - 0.034 + 0.068 * k, y + 0.03, top + 0.17), (last - 0.034 + 0.068 * k, y + 0.03, top + 0.29), 0.012, (0.70, 0.72, 0.76))
    S.sphere("punch-knob", (last, y + 0.14, top + 0.355), (0.055, 0.055, 0.04), R.WOOD_D)
    C.mac((last + 0.27, 0.12, top), 0.56, facing=-16, aim_r=(84, -4, 0), aim_l=(20, 14, 0))
    print("mac hand", Y.reach(-1, (last + 0.03, y + 0.14, top + 0.40), "mac"))
    card = (-0.66, 0.17)
    S.box("card", (*card, top + 0.006), (0.34, 0.26, 0.01), (0.99, 0.98, 0.95), rot=(0, 0, 9), bevel=0.002)
    fl = []
    for i in range(3):
        qx, qy = card[0] - 0.10 + 0.10 * i, card[1] + 0.035 * (-1) ** i + 0.012 * (i - 1)
        for k in range(5):
            a = 2 * math.pi * k / 5 + 0.3
            S.sphere(f"flower{i}{k}", (qx + 0.026 * math.cos(a), qy + 0.026 * math.sin(a), top + 0.014), (0.018, 0.018, 0.004), ((0.86, 0.36, 0.50), (0.40, 0.44, 0.80), (0.94, 0.66, 0.22))[i])
            fl.append(f"flower{i}{k}")
        S.sphere(f"flower{i}c", (qx, qy, top + 0.018), (0.012, 0.012, 0.004), (0.98, 0.88, 0.50))
        fl.append(f"flower{i}c")
    every = ["strip", "card"] + holes + fl
    return {"every": every, "least": {f: 0.4 for f in fl}, "out": {"groups": GROUPS, "holesInEachGroup": EACH, "strips": 1, "cards": 1}}


if __name__ == "__main__":
    hero.run(NAME, build, ((0.0, -2.2, 1.95), (0.0, 0.05, 0.84), 45), (-0.3, -0.5, 0.8), size=hero.SCENE)
