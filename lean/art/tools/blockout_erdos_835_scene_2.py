"""Block-out for scene-2 of `erdos-835`: a long finite search. Tray after tray goes from the first stack to the second, and the first is nearly gone.

A tray stands for one step of the search. It has no ribbon, because each case of the page has two classes, not one.

    blender-python lean/art/tools/blockout_erdos_835_scene_2.py OUT_DIR [--draft]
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

import seed_trays as T  # noqa: E402

NAME, TODO, DONE, TOP = "erdos-835-scene-2", 2, 13, 0.36


def build():
    C.start(False)
    S.box("floor", (0, 0, -0.05), (30, 30, 0.1), (0.74, 0.70, 0.60), bevel=0)
    S.box("glass", (0, 2.6, 2.0), (30, 0.05, 6), (0.86, 0.90, 0.82), bevel=0)
    for i in range(-3, 4):
        S.box(f"glass-post{i}", (1.3 * i + 0.4, 2.52, 2.0), (0.09, 0.09, 6), (0.94, 0.93, 0.88), bevel=0.006)
    S.box("table", (0.35, 0.0, TOP - 0.035), (2.0, 0.80, 0.07), (0.62, 0.45, 0.31), bevel=0.012)
    for x in (-0.55, 1.25):
        for y in (-0.3, 0.3):
            S.box(f"table-leg{x}{y}", (x, y, (TOP - 0.07) / 2), (0.08, 0.08, TOP - 0.07), (0.48, 0.34, 0.24), bevel=0.006)
    h, names = 0.066, []

    def flat(name, x, y, z):
        S.box(name, (x, y, z + h / 2 - 0.003), (0.40, 0.26, h - 0.008), T.WOOD, bevel=0.007)
        S.box(name + "-soil", (x, y, z + h - 0.006), (0.35, 0.21, 0.006), T.HOLE, bevel=0)
        names.append(name)

    for i in range(TODO):
        flat(f"todo{i}", -0.32, -0.06, TOP + h * i)
    for i in range(DONE):
        flat(f"done{i}", 1.02, -0.06, TOP + h * i)
    C.mac((0.34, 0.12, TOP), 0.58, facing=6, mood="happy")
    g = Vector((0.36, -0.20, TOP + 0.16))
    flat("now", *g)
    print("mac hands", Y.reach(-1, g + Vector((-0.16, 0.10, 0.03)), "mac"), Y.reach(1, g + Vector((0.16, 0.10, 0.03)), "mac"))
    C.tla((-1.14, -0.02, 0), 1.18, facing=22, tail=-70)
    print("hand left", Y.reach(1, (-0.74, -0.36, 0.62)))
    c = Y.world("tla-hand1") + Vector((0.05, -0.05, 0.02))
    S.box("tea-tray", c, (0.24, 0.17, 0.016), (0.50, 0.34, 0.22), bevel=0.004)
    Y.lathe("cup", (c.x, c.y, c.z + 0.008), [(0, 0), (0.034, 0), (0.05, 0.03), (0.052, 0.085), (0.046, 0.085), (0.044, 0.07), (0, 0.07)], (0.90, 0.94, 0.95), 32)
    S.cyl("tea", (c.x, c.y, c.z + 0.080), 0.044, 0.004, (0.62, 0.36, 0.16), verts=32)
    extra = [n + e for n in names for e in ("-soil",)]
    return {"held": [(-1, "mac"), (1, "mac")], "every": names, "over": names + extra, "bare": names + extra, "least": {n: 0.3 for n in names}, "out": {"traysToDo": TODO, "traysDone": DONE, "inHisHands": 1}}


if __name__ == "__main__":
    C.SKY = (0.95, 0.90, 0.78)
    hero.run(NAME, build, ((-0.05, -4.3, 1.75), (-0.05, 0.1, 0.70), 39), (-0.6, -0.5, 0.65), size=hero.SCENE)
