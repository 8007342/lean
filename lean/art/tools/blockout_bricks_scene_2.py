"""Block-out for scene-2 of `bricks`: each side of the brick 1 by 2 by 4 gets a side of the box 3 by 6 by 8 of its own.

A groove is a side of the box, a rod is a side of the brick, to one scale. The brick beside the board has its three edges in the colours of the rods.

    blender-python lean/art/tools/blockout_bricks_scene_2.py OUT_DIR [--draft]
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

import itertools  # noqa: E402

NAME, U, TOP, X0 = "bricks-scene-2", 0.165, 0.34, -0.86
BRICK, BOX = (1, 2, 4), (3, 6, 8)
TONE = {4: (0.74, 0.28, 0.20), 2: (0.95, 0.60, 0.30), 1: (0.32, 0.52, 0.66)}
BOARD, GROOVE, BENCH, BODY, LINE = (0.86, 0.74, 0.55), (0.44, 0.33, 0.25), (0.55, 0.42, 0.32), (0.90, 0.82, 0.68), (0.30, 0.20, 0.16)


def choose():
    """The largest side of the brick first; each takes a side of the box that is a multiple and still free."""
    assert all(b % a == 0 for a, b in zip(sorted(BRICK), sorted(BRICK)[1:])), "a harmonic brick"
    free, got = sorted(BOX), {}
    for s in sorted(BRICK, reverse=True):
        fit = [b for b in free if b % s == 0]
        got[s] = max(fit)
        free.remove(got[s])
    assert got == {4: 8, 2: 6, 1: 3} and [b for b in BOX if b % 4 == 0] == [8] and [b for b in BOX if b % 2 == 0] == [6, 8]
    return got


def build():
    got = choose()
    C.start(False)
    Y.ground((0.72, 0.68, 0.67))
    S.box("wall", (0, 3.0, 1.5), (12, 0.3, 3.0), (0.84, 0.80, 0.80), bevel=0)
    S.box("bench", (0.10, 0, TOP - 0.05), (2.75, 1.36, 0.10), BENCH, bevel=0.015)
    for x in (-1.12, 1.32):
        S.box(f"bench-leg{x}", (x, 0, (TOP - 0.10) / 2), (0.14, 1.10, TOP - 0.10), (0.44, 0.33, 0.25), bevel=0.01)
    things, rods, h = [], [], 0.075
    things.append(S.box("board", (X0 + 4 * U, 0.16, TOP + h / 2), (8 * U + 0.14, 0.86, h), BOARD, bevel=0.012).name)
    for k, (s, b) in enumerate(got.items()):                # the longest groove is the farthest
        y, z = 0.16 + (1 - k) * 0.27, TOP + h
        things.append(S.box(f"groove{b}", (X0 + b * U / 2, y, z + 0.001), (b * U, 0.150, 0.004), GROOVE, bevel=0).name)
        for i in range(b // s):
            rods.append(S.box(f"rod{s}-{i}", (X0 + (i + 0.5) * s * U, y, z + 0.052), (s * U - 0.008, 0.128, 0.098), TONE[s], bevel=0.010).name)
            for j in range(1, s):                           # thin lines mark the cells
                things.append(S.box(f"cell{s}-{i}{j}", (X0 + (i * s + j) * U, y, z + 0.1015), (0.006, 0.112, 0.002), LINE, bevel=0).name)
    assert sum(int(n[3]) for n in rods) == sum(BOX) == 17
    p = Vector((0.58, -0.52, TOP))                          # the brick: 4 to the right, 2 to the back, 1 up
    size = Vector((4 * U, 2 * U, U))
    things.append(S.box("brick", p + size / 2, tuple(size), BODY, bevel=0.004).name)
    t, corner, edges = 0.034, p + Vector((0, 0, U)), []
    edges.append(S.box("edge4", corner + Vector((2 * U, 0, 0)), (4 * U, t, t), TONE[4], bevel=0.004).name)
    edges.append(S.box("edge2", corner + Vector((0, U, 0)), (t, 2 * U, t), TONE[2], bevel=0.004).name)
    edges.append(S.box("edge1", p + Vector((0, 0, U / 2)), (t, t, U), TONE[1], bevel=0.004).name)
    C.mac((1.20, 0.44, TOP), 0.48, facing=-38, aim_r=(20, 14, 0), aim_l=(20, 14, 0), mood="proud")
    C.tla((-1.62, 0.36, 0), 0.98, facing=22)
    Y.tail_out(-1)
    Y.dress((0.74, 0.31, 0.24))
    Y.look_down(-6)
    every = rods + edges
    return {"every": every, "over": every + things, "bare": every + things, "gap": 40, "least": {n: 0.5 for n in every},
            "out": {"brick": BRICK, "box": BOX, "grooveOfEachSide": {str(s): b for s, b in got.items()}, "rods": {str(s): b // s for s, b in got.items()}}}


if __name__ == "__main__":
    C.SKY = (0.84, 0.80, 0.80)
    hero.run(NAME, build, ((-0.24, -2.95, 2.6), (-0.24, 0.12, 0.38), 33, False), (-0.5, -0.45, 0.8), size=hero.SCENE)
