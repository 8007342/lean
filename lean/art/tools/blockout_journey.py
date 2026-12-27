"""Block-out for the hero of `journey`: the open garden gate, and a map table with a model of the garden and one marker at the start of its path.

    blender-python lean/art/tools/blockout_journey.py OUT_DIR [--draft]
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
NAME, GATE, WOOD, WOOD_D = "journey", (0.24, 0.46, 0.34), (0.68, 0.50, 0.32), (0.46, 0.32, 0.20)
COUNT, TX, TY, TOP = 11, 0.86, -0.62, 0.62


def build():
    C.start(False)
    C.SKY = (0.95, 0.90, 0.82)
    S.box("grass", (0, 6, -0.1), (40, 26, 0.2), (0.60, 0.72, 0.46), bevel=0)
    for i, (x, r) in enumerate(((-6, 5), (3, 6.5), (11, 5))):
        S.sphere(f"tree-line{i}", (x, 15, 0), (r, 2, 2.3), ((0.50, 0.66, 0.46), (0.56, 0.70, 0.50), (0.48, 0.64, 0.45))[i])
    way = [(-0.95, -4.0), (0.05, -4.0), (0.02, 0.8), (0.35, 3.0), (1.4, 5.5), (0.9, 5.5), (-0.35, 3.0), (-0.92, 0.8)]
    Y.prism("way", way, 0.0, 0.012, (0.84, 0.76, 0.60), bevel=0)
    for s, x0, x1 in ((-1, -7.0, -1.12), (1, 0.22, 7.0)):   # the garden hedge on both sides of the gate
        S.box(f"hedge{s}", ((x0 + x1) / 2, 1.0, 0.46), (x1 - x0, 0.42, 0.92), C.GREEN_D, bevel=0.09)
    for i in range(16):                                     # beds behind the hedge, seen through the gate and over the hedge
        x = -4.2 + 0.62 * i
        if -1.0 < x < 0.7:
            continue
        S.sphere(f"bush{i}", (x, 2.6 + 0.5 * (i % 3), 0.42), (0.42, 0.34, 0.55), (C.GREEN, (0.50, 0.68, 0.42), C.GREEN_D)[i % 3])
    for x in (-1.0, 0.10):
        S.box(f"gate-post{x}", (x, 1.0, 0.85), (0.15, 0.15, 1.7), WOOD, bevel=0.02)
        S.sphere(f"gate-ball{x}", (x, 1.0, 1.76), (0.09,) * 3, WOOD)
    arch = [(-0.45 + 0.55 * math.cos(math.radians(a)), 1.0, 1.62 + 0.34 * math.sin(math.radians(a))) for a in range(0, 181, 15)]
    C.tube("gate-arch", arch, 0.045, WOOD)
    ang = math.radians(-150)                                # the leaf hangs on the left post and stands wide open, towards us
    hinge, u = Vector((-0.95, 0.92, 0)), Vector((math.cos(ang), math.sin(ang), 0))
    for i in range(5):
        p = hinge + u * (0.06 + 0.17 * i)
        S.box(f"leaf{i}", (p.x, p.y, 0.62), (0.055, 0.035, 1.02 + 0.10 * math.sin(math.pi * i / 4)), GATE, rot=(0, 0, math.degrees(ang)), bevel=0.01)
    for z in (0.32, 0.90):
        m = hinge + u * 0.40
        S.box(f"leaf-bar{z}", (m.x, m.y, z), (0.80, 0.045, 0.08), GATE, rot=(0, 0, math.degrees(ang)), bevel=0.01)
    end = hinge + u * 0.80
    C.tla((end.x - 0.36, end.y - 0.02, 0), 1.25, facing=10, aim_r=(24, 16, 0), tail=66)
    Y.look_down(-6)
    body = bpy.data.objects["tla-body"]
    print("hands left", Y.reach(1, (end.x + 0.02, end.y - 0.02, 0.86)))
    F.rod("strap", body, (-0.10, -0.12, 0.70), (0.21, -0.19, 0.42), 0.014, 0.014, (0.58, 0.44, 0.28))
    F.rbox("satchel", body, (0.25, -0.12, 0.36), (0.085, 0.045, 0.075), 0.02, (0.74, 0.62, 0.42))
    # the map table: a low table with the garden as a model
    S.box("table", (TX, TY, TOP - 0.03), (1.42, 0.92, 0.06), WOOD, bevel=0.012)
    for s in (-1, 1):
        for t in (-1, 1):
            S.box(f"table-leg{s}{t}", (TX + 0.60 * s, TY + 0.36 * t, (TOP - 0.06) / 2), (0.08, 0.08, TOP - 0.06), WOOD_D, bevel=0.008)
    S.box("model-ground", (TX, TY, TOP + 0.012), (1.30, 0.80, 0.024), (0.56, 0.70, 0.44), bevel=0.006)
    z = TOP + 0.024
    spot = [Vector((TX - 0.50 + 0.10 * i, TY - 0.17 + 0.20 * math.sin(0.62 * i) * (0.35 + 0.065 * i), z)) for i in range(COUNT)]
    C.tube("model-path", [p + Vector((0, 0, 0.001)) for p in spot], 0.018, (0.86, 0.78, 0.62))
    stones = []
    for i, p in enumerate(spot):
        S.cyl(f"model-stone{i}", p + Vector((0, 0, 0.010)), 0.034, 0.024, (0.90, 0.89, 0.84), verts=28)
        stones.append(f"model-stone{i}")
    rows = [(TX + 0.12, TY + 0.31), (TX + 0.30, TY + 0.28), (TX + 0.52, TY - 0.28), (TX + 0.36, TY - 0.32), (TX + 0.08, TY - 0.32), (TX + 0.56, TY + 0.30)]
    for i, (x, y) in enumerate(rows):                       # small round trees
        S.capsule(f"model-trunk{i}", (x, y, z), (x, y, z + 0.06), 0.008, WOOD_D)
        S.sphere(f"model-tree{i}", (x, y, z + 0.09), (0.042, 0.042, 0.046), C.GREEN_D if i % 2 else C.GREEN)
    a = spot[0]
    Y.lathe("marker", a + Vector((0, 0, 0.022)), [(0.0, 0.0), (0.026, 0.0), (0.024, 0.012), (0.010, 0.03), (0.012, 0.055), (0.024, 0.07), (0.024, 0.088), (0.0, 0.102)], (0.86, 0.30, 0.20))
    C.mac((TX - 0.26, TY + 0.17, z), 0.58, facing=-10, aim_r=(74, 14, 0), aim_l=(20, 14, 0))
    h = Y.world("mac-hand_r")
    tip = a + Vector((-0.02, -0.03, 0.17))
    S.capsule("signal-stick", h, tip, 0.011, WOOD_D)
    d = (tip - h).normalized()
    C.poly("signal-flag", [tip - 0.02 * d, tip - 0.17 * d, tip - 0.08 * d + Vector((-0.17, -0.03, 0.04))], (0.20, 0.52, 0.50), 0.008)
    every = ["marker"] + stones
    return {"every": every, "over": every + ["model-path"], "bare": ["marker"], "least": {s: 0.3 for s in stones},
            "out": {"markers": 1, "markerOnStone": 0, "modelStones": COUNT, "gate": "open"}}


if __name__ == "__main__":
    hero.run(NAME, build, ((-0.36, -4.7, 2.05), (-0.36, 0.2, 0.80), 36), (-0.6, -0.4, 0.7))
