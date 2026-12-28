"""Block-out for the new hero of `erdos-1084-easy-upper-d2`: one pot, six round it, and an eighth for which the ring has no room.

A pot is a point with a circle of width 1 round it. Asserted: the six middles are exactly 1 from the middle one and from their neighbours, no two circles
overlap, and the eighth pot is outside the ring. (The older layout is blockout_erdos_1084.py.)

    blender-python lean/art/tools/blockout_erdos_1084_easy_upper_d2.py OUT_DIR [--draft]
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

NAME, R, PH, TOP, CX, CY = "erdos-1084-easy-upper-d2", 0.165, 0.20, 0.52, -0.12, -0.02
CLAY, CLAY_L, SOIL, SPROUT, WOOD = (0.80, 0.46, 0.30), (0.88, 0.55, 0.37), (0.26, 0.18, 0.13), (0.42, 0.64, 0.34), (0.60, 0.43, 0.29)


def pot(name, x, y):
    """The rim is the widest part, exactly R wide, so that two pots touch at their rims."""
    Y.lathe(name, (x, y, TOP), [(0, 0), (0.70 * R, 0), (0.88 * R, 0.72 * PH), (0.90 * R, 0.72 * PH)] + [(0.90 * R, 0.73 * PH), (0.84 * R, 0.90 * PH), (0, 0.90 * PH)], CLAY, 64)
    Y.lathe(name + "-rim", (x, y, TOP), [(0, 0.71 * PH), (0.985 * R, 0.71 * PH), (R, 0.74 * PH), (R, 0.98 * PH), (0.985 * R, PH), (0.86 * R, PH), (0.85 * R, 0.92 * PH), (0, 0.92 * PH)], CLAY_L, 64)
    S.cyl(name + "-soil", (x, y, TOP + 0.925 * PH), 0.85 * R, 0.006, SOIL, verts=64)
    S.capsule(name + "-stem", (x, y, TOP + 0.92 * PH), (x, y, TOP + 0.92 * PH + 0.030), 0.006, SPROUT)
    S.sphere(name + "-sprout", (x, y, TOP + 0.92 * PH + 0.038), (0.020, 0.020, 0.013), SPROUT)
    return [name + e for e in ("", "-rim", "-soil", "-stem", "-sprout")]


def build():
    mids = [Vector((CX, CY))] + [Vector((CX + 2 * R * math.cos(math.radians(60 * k)), CY + 2 * R * math.sin(math.radians(60 * k)))) for k in range(6)]
    extra = Vector((0.80, -0.16))
    assert all(abs((m - mids[0]).length - 2 * R) < 1e-6 for m in mids[1:]), "all six touch the middle one"
    assert all(abs((mids[1 + k] - mids[1 + (k + 1) % 6]).length - 2 * R) < 1e-6 for k in range(6)), "and each touches its neighbours: the ring is full"
    assert min((a - b).length for i, a in enumerate(mids) for b in mids[:i]) > 2 * R - 1e-6, "no two pots overlap"
    assert (extra - mids[0]).length > 2 * 2 * R, "the eighth stands outside the ring"
    C.start(False)
    S.box("floor", (0, 0, -0.05), (40, 30, 0.1), (0.78, 0.75, 0.66), bevel=0)
    S.box("glass", (0, 4.6, 2), (40, 0.05, 6), (0.86, 0.93, 0.90), bevel=0)
    for i in range(-4, 5):
        S.box(f"glass-post{i}", (1.5 * i + 0.3, 4.5, 2), (0.09, 0.09, 6), (0.98, 0.97, 0.93), bevel=0.006)
    S.box("table", (0.20, 0, TOP - 0.035), (2.80, 1.24, 0.07), WOOD, bevel=0.012)
    for x in (-1.05, 1.45):
        S.box(f"leg{x}", (x, -0.50, (TOP - 0.07) / 2), (0.10, 0.10, TOP - 0.07), (0.48, 0.34, 0.23), bevel=0.006)
    parts = []
    for i, m in enumerate(mids):
        parts += pot(f"pot{i}", m.x, m.y)
    parts += pot("pot-extra", extra.x, extra.y)
    C.mac((1.42, -0.06, TOP), 0.50, facing=-34, aim_r=(20, 14, 0), aim_l=(20, 14, 0), mood="puzzled")
    C.tla((-1.58, 0.42, 0), 0.98, facing=24)
    Y.tail_out(-1)
    Y.apron((0.36, 0.56, 0.42), (0.28, 0.46, 0.34))
    Y.look_down(-4)
    every = [n for n in parts if n.endswith(("-rim", "-soil"))]
    return {"gap": 40, "every": every, "over": parts, "bare": parts, "least": {n: 0.25 for n in every},
            "out": {"potsInTheRing": 6, "potsInTheMiddle": 1, "potsOutside": 1, "unit": 2 * R, "touchingPairs": sum(abs((a - b).length - 2 * R) < 1e-6 for i, a in enumerate(mids) for b in mids[:i])}}


if __name__ == "__main__":
    C.SKY = (0.92, 0.95, 0.90)
    hero.run(NAME, build, ((-0.17, -3.42, 2.8), (-0.17, 0.06, 0.62), 36, False), (0.5, -0.4, 0.75))
