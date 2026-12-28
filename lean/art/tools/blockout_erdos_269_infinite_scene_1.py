"""Block-out for scene-1 of `erdos-269-infinite`: the level in the jar lies between two notches of a ruler, and of a finer one too.

The level is the real sum for P = all primes, about 1.7877. The camera is exactly as high as the level, so that it is a level line in the picture.

    blender-python lean/art/tools/blockout_erdos_269_infinite_scene_1.py OUT_DIR [--draft]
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

import packing_table as T  # noqa: E402

NAME, UNIT, TOP, RULERS = "erdos-269-infinite-scene-1", 0.40, 0.42, (3, 7)
LEVEL = TOP + UNIT * float(T.total())
LONG = 2.2                                                  # units on a ruler: the level lies between two notches of each
PINE, NOTCH, GOLD, GLASS = (0.86, 0.70, 0.46), (0.28, 0.20, 0.16), (1.0, 0.86, 0.46), (0.88, 0.94, 0.95)


def build():
    v = T.total()
    parts = {b: float(v * b) % 1 for b in RULERS}
    assert all(0.3 < p < 0.7 for p in parts.values()), parts
    assert all(math.floor(v * b) >= 1 and math.floor(v * b) + 1 <= LONG * b for b in RULERS), "a notch below and a notch above"
    C.start(False)
    S.box("floor", (0, 0, -0.05), (30, 30, 0.1), (0.76, 0.73, 0.64), bevel=0)
    S.box("glass", (0, 2.6, 2), (30, 0.05, 6), (0.92, 0.95, 0.90), bevel=0)
    for i in range(-3, 4):
        S.box(f"glass-post{i}", (1.3 * i + 0.65, 2.52, 2), (0.08, 0.08, 6), (0.98, 0.97, 0.93), bevel=0.006)
    S.box("table", (0.52, 0, TOP - 0.035), (2.1, 0.8, 0.07), (0.70, 0.53, 0.36), bevel=0.01)
    for x in (-0.42, 1.46):
        for y in (-0.3, 0.3):
            S.box(f"leg{x}{y}", (x, y, (TOP - 0.07) / 2), (0.08, 0.08, TOP - 0.07), (0.54, 0.40, 0.27), bevel=0.006)
    y, r, h = -0.10, 0.20, 2 * UNIT + 0.05
    S.cyl("light", (0, y, (TOP + LEVEL) / 2), r, LEVEL - TOP, GOLD, verts=96)
    S.cyl("jar", (0, y, (LEVEL + TOP + h) / 2), r, TOP + h - LEVEL, GLASS, verts=96)
    C.torus("jar-rim", (0, y, TOP + h), r, 0.016, (0.70, 0.82, 0.84))
    names = ["light", "jar", "jar-rim"]
    for b, x in zip(RULERS, (-0.33, 0.33)):
        S.box(f"ruler{b}", (x, y, TOP + LONG * UNIT / 2), (0.16, 0.03, LONG * UNIT), PINE, bevel=0.003)
        names.append(f"ruler{b}")
        for i in range(1, int(LONG * b) + 1):               # a notch at every whole number of 1/b, also above the level
            S.box(f"notch{b}-{i}", (x, y - 0.0165, TOP + UNIT * i / b), (0.13, 0.006, 0.009), NOTCH, bevel=0)
            names.append(f"notch{b}-{i}")
        S.capsule(f"thread{b}", (math.copysign(r, x), y - 0.03, LEVEL), (x + math.copysign(0.10, x), y - 0.03, LEVEL), 0.005, (0.80, 0.16, 0.14))
        names.append(f"thread{b}")
    C.tla((-1.10, -0.10, 0), 1.10, facing=16, tail=-70)
    Y.apron((0.80, 0.62, 0.40), (0.70, 0.52, 0.32))
    print("hand left", Y.reach(1, (-0.43, -0.16, 0.74)))
    C.mac((0.82, -0.02, TOP), 0.60, facing=-20, aim_l=(18, 16, 0), mood="curious")
    print("mac hand", Y.reach(-1, (0.44, -0.12, TOP + 0.34), "mac"))
    return {"every": names, "over": names, "bare": names, "least": {n: 0.2 for n in names},
            "out": {"primes": "all", "level": float(v), "rulers": {str(b): {"notchesPerUnit": b, "levelInNotches": float(v * b)} for b in RULERS}}}


def after():
    z = [hero.on_picture((x, -0.13, LEVEL))[1] for x in (-0.4, 0.0, 0.4)]
    assert max(z) - min(z) < 1e-6, "the level is a level line in the picture"
    gap = {b: min(abs(hero.on_picture((0.33, -0.1165, TOP + UNIT * i / b))[1] - z[0]) * S.H for i in range(1, int(LONG * b) + 1)) for b in RULERS}
    assert min(gap.values()) > 6, gap
    return {"nearestNotchPx": {str(b): round(g, 1) for b, g in gap.items()}}


if __name__ == "__main__":
    C.SKY = (0.95, 0.96, 0.90)
    hero.run(NAME, build, ((-0.12, -3.9, LEVEL), (-0.12, 0.0, LEVEL - 0.36), 40), (-0.4, -0.5, 0.75), after, size=hero.SCENE)
