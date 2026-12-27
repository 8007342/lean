"""Block-out for scene-2 of `p-in-np`: a fenced group of pigeonholes, and a closed curtain beside it.

Every pigeonhole that one can see is inside the teal cord. Nothing shows whether there are more behind the curtain: that is the open question.

    blender-python lean/art/tools/blockout_p_in_np_scene_2.py OUT_DIR [--draft]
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

NAME, COLS, ROWS, X0, Z0, W, H = "p-in-np-scene-2", 6, 5, -0.98, 0.62, 0.27, 0.23


def build():
    C.start(False)
    R.room((0.60, 0.62, 0.48), (0.46, 0.36, 0.27))
    R.holes(X0, Z0, COLS, ROWS, W, H)
    x1, z1 = X0 + COLS * W, Z0 + ROWS * H
    m, y = 0.055, R.BACK - 0.27
    corner = [(X0 - m, Z0 - m), (x1 + m, Z0 - m), (x1 + m, z1 + m), (X0 - m, z1 + m)]
    cords = []
    for i in range(4):                                      # the cord goes all the way round
        a, b = corner[i], corner[(i + 1) % 4]
        S.capsule(f"cord{i}", (a[0], y, a[1]), (b[0], y, b[1]), 0.018, (0.10, 0.56, 0.54))
        S.sphere(f"cord-pin{i}", (a[0], y, a[1]), (0.03,) * 3, R.BRASS)
        cords += [f"cord{i}", f"cord-pin{i}"]
    n, c0, c1, v = 220, x1 + 0.12, 3.4, []                  # the curtain: heavy folds, from above the picture to the floor
    for i in range(n + 1):
        x = c0 + (c1 - c0) * i / n
        d = R.BACK - 0.36 + 0.075 * math.sin(2 * math.pi * (x - c0) / 0.24)
        v += [(x, d, 0.012), (x, d, 3.2)]
    o = Y.mesh("curtain", v, [(2 * i, 2 * i + 2, 2 * i + 3, 2 * i + 1) for i in range(n)], (0.44, 0.24, 0.27))
    for p in o.data.polygons:
        p.use_smooth = True
    S.box("curtain-end", (c0 - 0.004, R.BACK - 0.17, 1.6), (0.012, 0.36, 3.2), (0.38, 0.20, 0.23), bevel=0)      # it is closed at the side too
    C.tla((-1.42, 0.30, 0), 0.92, facing=18, tail=-66)
    Y.look_down(-6)
    C.mac((0.98, 0.45, 0), 0.62, facing=-14, aim_r=(20, 14, 0), aim_l=(20, 14, 0), mood="curious")
    every = cords
    return {"every": every, "least": {**{f"cord{i}": 0.9 for i in range(4)}, **{f"cord-pin{i}": 0.7 for i in range(4)}}, "out": {"holesInTheFence": COLS * ROWS, "holesOutside": 0, "curtain": "closed"}}


if __name__ == "__main__":
    hero.run(NAME, build, ((-0.12, -4.0, 1.45), (-0.12, 0.8, 0.98), 38), (-0.35, -0.6, 0.72), size=hero.SCENE)
