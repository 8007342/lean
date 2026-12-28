"""Block-out for scene-1 of `smooth-extension`: one patch of yellow gravel for each term, side by side along the chalk line.

Each patch has half the area of the one before, as the terms of the page are at most 2 ** -n.

    blender-python lean/art/tools/blockout_smooth_extension_scene_1.py OUT_DIR [--draft]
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

NAME, SIDE, COUNT, GAP = "smooth-extension-scene-1", 0.86, 6, 0.06
GREY, YELLOW, CHALK, BOARD = (0.62, 0.62, 0.62), (0.90, 0.74, 0.36), (0.99, 0.99, 0.97), (0.52, 0.36, 0.23)


def build():
    sides = [SIDE * 2 ** (-n / 2) for n in range(COUNT)]
    areas = [s * s for s in sides]
    assert all(abs(b / a - 0.5) < 1e-9 for a, b in zip(areas, areas[1:])), "each patch has half the area of the last"
    C.start(False)
    S.box("grass", (0, 5, -0.1), (40, 30, 0.2), (0.56, 0.66, 0.42), bevel=0)
    S.box("hedge", (0, 4.2, 0.5), (30, 0.6, 1.0), (0.40, 0.54, 0.34), bevel=0.05)
    S.box("walk", (0, -1.0, 0.005), (40, 2.0, 0.02), GREY, bevel=0)                          # the old walk, up to the line
    S.box("line", (0, 0.0, 0.019), (40, 0.028, 0.012), CHALK, bevel=0)
    x, patches, boards = -(sum(sides) + GAP * (COUNT - 1)) / 2, [], []
    first = x
    for n, s in enumerate(sides):
        S.box(f"patch{n}", (x + s / 2, 0.016 + s / 2, 0.02), (s, s, 0.05), YELLOW, bevel=0.006)
        patches.append(f"patch{n}")
        x += s
        if n < COUNT - 1:                                   # a board between two neighbours
            S.box(f"board{n}", (x + GAP / 2, 0.016 + s / 2, 0.045), (0.028, s + 0.02, 0.09), BOARD, bevel=0.004)
            boards.append(f"board{n}")
            x += GAP
    C.mac((first - 0.30, 0.34, 0), 0.62, facing=30, aim_r=(24, 14, 0), aim_l=(52, 0, 0), mood="happy")
    h = Y.world("mac-hand_l")                               # the roller stands on the first patch
    r = Vector((first + 0.22, 0.36, 0.135))
    o = S.cyl("roller", r, 0.09, 0.26, (0.44, 0.48, 0.54), verts=48)
    o.rotation_euler = (math.radians(90), 0, 0)
    S.capsule("roller-stick", h, r + Vector((0, -0.15, 0)), 0.012, (0.66, 0.46, 0.28))
    S.capsule("roller-axle", r + Vector((0, -0.15, 0)), r, 0.012, (0.66, 0.46, 0.28))
    C.tla((1.18, 0.72, 0), 1.16, facing=-14, tail=-66)
    Y.look_down(-5)
    print("hand left", Y.reach(-1, (0.88, 0.28, 0.42)))
    h = Y.world("tla-hand-1")
    e = h + Vector((-0.02, -0.07, 0.0))
    o = S.cyl("reel", e, 0.085, 0.05, (0.30, 0.50, 0.56), verts=48)
    o.rotation_euler = (math.radians(90), 0, 0)
    S.capsule("reel-string", e + Vector((-0.08, 0, 0)), (e.x - 0.14, 0.0, 0.026), 0.006, CHALK)
    every = patches + boards
    return {"held": [(1, "mac")], "every": every, "over": every + ["line", "roller", "roller-stick", "roller-axle", "reel-string"], "bare": every + ["roller", "roller-stick", "roller-axle"], "least": {"patch0": 0.5, "board0": 0.4},
            "out": {"patches": COUNT, "areaOfEachToTheLast": 0.5, "boards": len(boards)}}


if __name__ == "__main__":
    C.SKY = (0.82, 0.90, 0.94)
    hero.run(NAME, build, ((0.0, -4.0, 2.55), (0.0, 0.42, 0.46), 38), (-0.6, -0.3, 0.75), size=hero.SCENE)
