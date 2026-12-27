"""Block-out for the hero of `millennium`: seven far landmarks, seen from the lookout. Both friends are on the garden side of the wall.

    blender-python lean/art/tools/blockout_millennium.py OUT_DIR [--draft]

The seven landmarks have different forms, about the same height and the same colour, so that none of them is more than the others.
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
NAME, WALL, FAR_Y, BLUE, BRASS = "millennium", 0.55, 60.0, (0.44, 0.55, 0.70), (0.84, 0.64, 0.28)


def landmark(i, x, z):
    """One object for each of the seven, about 4 high."""
    y, turn = FAR_Y, lambda prof: Y.lathe(f"mark{i}", (x, y, z), prof, BLUE, 40)
    if i == 0:                                              # a round tower with a pointed roof
        return turn([(0, 0), (0.7, 0), (0.55, 2.7), (0.8, 2.75), (0, 4.0)])
    if i == 1:                                              # a stepped hill
        return turn([(0, 0), (2.0, 0), (2.0, 0.9), (1.45, 0.9), (1.45, 1.9), (0.9, 1.9), (0.9, 2.9), (0.45, 2.9), (0.45, 3.8), (0, 3.8)])
    if i == 2:                                              # an arch
        out = [(1.6 * math.cos(math.radians(a)), 2.3 + 1.6 * math.sin(math.radians(a))) for a in range(0, 181, 12)]
        inn = [(1.0 * math.cos(math.radians(a)), 2.3 + 1.0 * math.sin(math.radians(a))) for a in range(180, -1, -12)]
        pts = [(1.6, 0)] + out + [(-1.6, 0), (-1.0, 0)] + inn + [(1.0, 0)]
        return Y.front(f"mark{i}", [(x + a, z + b) for a, b in pts], y, y + 0.8, BLUE)
    if i == 3:                                              # a dome on a drum
        return turn([(0, 0), (1.35, 0), (1.35, 1.7), (1.6, 1.75)] + [(1.5 * math.cos(math.radians(a)), 1.8 + 1.9 * math.sin(math.radians(a))) for a in range(0, 90, 10)] + [(0.12, 3.7), (0.1, 4.0), (0, 4.0)])
    if i == 4:                                              # a slender needle
        return turn([(0, 0), (0.62, 0), (0.62, 0.35), (0.42, 0.4), (0.26, 3.6), (0, 4.1)])
    if i == 5:                                              # a sharp mountain
        return Y.front(f"mark{i}", [(x - 2.1, z), (x + 2.0, z), (x + 0.9, z + 2.1), (x + 0.45, z + 2.5), (x - 0.1, z + 4.0), (x - 0.75, z + 2.3), (x - 1.2, z + 1.9)], y, y + 0.8, BLUE)
    return turn([(0, 0), (0.5, 0), (0.42, 2.1), (1.25, 2.6), (1.45, 3.1), (1.2, 3.6), (0.6, 3.9), (0, 4.0)])      # a stone mushroom


def build():
    C.start(False)
    C.SKY = (0.86, 0.90, 0.92)
    S.box("terrace", (0, -2.0, -0.1), (16, 5.4, 0.2), (0.86, 0.78, 0.62), bevel=0)
    S.box("wall", (0, WALL, 0.27), (16, 0.34, 0.54), (0.74, 0.70, 0.62), bevel=0.02)
    for i in range(-9, 10):
        S.box(f"cap{i}", (0.84 * i, WALL, 0.57), (0.82, 0.42, 0.08), (0.82, 0.78, 0.69) if i % 2 else (0.78, 0.74, 0.65), bevel=0.02)
    S.box("land", (0, 40, -3.0), (160, 74, 0.1), (0.66, 0.76, 0.68), bevel=0)           # the wide land beyond, far below
    for i, (x, y, r) in enumerate(((-16, 26, 9), (4, 34, 12), (21, 28, 10))):
        S.sphere(f"rise{i}", (x, y, -3.2), (r, 5, 1.1), ((0.60, 0.72, 0.62), (0.66, 0.76, 0.70), (0.62, 0.73, 0.65))[i])
    S.box("far-ridge", (0, FAR_Y + 2, -2.4), (170, 2, 1.8), (0.60, 0.70, 0.78), bevel=0.3)
    marks = []
    for i in range(7):
        x = -26.5 + 9 * i + (0.5 if i % 2 else -0.3)
        landmark(i, x, -1.8)
        marks.append(f"mark{i}")
    x, y = 0.55, -0.12                                      # the telescope on its stand
    top = Vector((x, y, 0.84))
    for a in (90, 210, 330):
        S.capsule(f"stand{a}", (x + 0.26 * math.cos(math.radians(a)), y + 0.26 * math.sin(math.radians(a)), 0), top, 0.018, (0.46, 0.32, 0.20))
    d = Vector((0.16, 1, 0.10)).normalized()
    S.capsule("scope-a", top - 0.36 * d + Vector((0, 0, 0.05)), top + 0.10 * d + Vector((0, 0, 0.05)), 0.042, BRASS)
    S.capsule("scope-b", top + 0.08 * d + Vector((0, 0, 0.05)), top + 0.52 * d + Vector((0, 0, 0.05)), 0.058, BRASS)
    S.capsule("scope-c", top + 0.50 * d + Vector((0, 0, 0.05)), top + 0.55 * d + Vector((0, 0, 0.05)), 0.068, (0.70, 0.50, 0.20))
    C.tla((-0.10, -0.42, 0), 1.25, facing=118, aim_r=(20, 14, 0), tail=-30)               # he looks out, and we see his face from the side
    bpy.data.objects["tla-head"].rotation_euler.z += math.radians(-64)
    body = bpy.data.objects["tla-body"]
    print("hands left", Y.reach(-1, tuple(top - 0.30 * d + Vector((0, 0, 0.07)))))
    F.rod("strap", body, (0.10, -0.13, 0.70), (-0.20, -0.17, 0.42), 0.014, 0.014, (0.50, 0.38, 0.24))
    F.rbox("satchel", body, (-0.24, -0.08, 0.36), (0.07, 0.05, 0.075), 0.02, (0.74, 0.62, 0.42))
    C.mac((1.42, WALL - 0.04, 0.61), 0.52, facing=-128, aim_r=(20, 14, 0), aim_l=(100, -10, 0), mood="curious")
    h = Y.world("mac-hand_l")
    e = Vector((-0.05, 1, 0.03)).normalized()
    S.capsule("spy-a", h - 0.07 * e, h + 0.05 * e, 0.020, BRASS)
    S.capsule("spy-b", h + 0.04 * e, h + 0.16 * e, 0.028, BRASS)
    return {"every": marks, "over": marks, "bare": marks, "out": {"landmarks": 7, "friendsOnTheGardenSide": 2}}


def after():
    at = [hero.on_picture((-26.5 + 9 * i, FAR_Y, 0)) for i in range(7)]
    assert all(0.02 < x < 0.98 and 0 < y < 1 for x, y in at), at
    return {}


if __name__ == "__main__":
    hero.run(NAME, build, ((0.25, -4.2, 1.75), (0.25, 0.6, 0.98), 34), (-0.55, -0.45, 0.7), after)
