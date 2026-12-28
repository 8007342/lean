"""Block-out for scene-1 of `loomis-whitney`: the block body, and beside it the same body as upright columns. One column is lit and throws two thin shadows.

The page keeps x and y fixed first and integrates over z: this is one column. Its shadows on the two walls are as high as the column.

    blender-python lean/art/tools/blockout_loomis_whitney_scene_1.py OUT_DIR [--draft]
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

NAME, B, GAP, GAPY = "loomis-whitney-scene-1", 0.16, 0.34, 0.46
HEIGHTS = {(0, 1): 1, (1, 1): 2, (2, 1): 3, (1, 0): 1, (2, 0): 1}          # (x, y): number of blocks
LIT, X0, Y0, WX, WY = (2, 1), -0.10, -0.02, -0.62, 0.98
ORANGE, PALE, BOARD, COAL = (0.96, 0.52, 0.18), (0.80, 0.52, 0.32), (0.93, 0.92, 0.90), (0.22, 0.22, 0.26)


def column(prefix, x, y, n, colour, z0=0.03):
    for k in range(n):
        S.box(f"{prefix}{k}", (x, y, z0 + B * (k + 0.5)), (B - 0.006, B - 0.006, B - 0.006), colour, bevel=0.008)
    return [f"{prefix}{k}" for k in range(n)]


def build():
    C.start(False)
    S.box("floor", (0, 0, -0.05), (30, 30, 0.1), (0.42, 0.40, 0.48), bevel=0)
    S.box("court", (0, 3.2, 1.0), (30, 0.2, 2.4), (0.52, 0.46, 0.54), bevel=0)
    x1, y1, top = 0.98, -0.30, 0.86
    S.box("board-floor", ((WX + x1) / 2, (WY + y1) / 2, 0.015), (x1 - WX, WY - y1, 0.03), BOARD, bevel=0)
    S.box("board-back", ((WX + x1) / 2, WY + 0.015, top / 2), (x1 - WX, 0.03, top), BOARD, bevel=0)
    S.box("board-left", (WX - 0.015, (WY + y1) / 2, top / 2), (0.03, WY - y1, top), (0.88, 0.87, 0.86), bevel=0)
    parts, lit = [], []
    for (i, j), n in HEIGHTS.items():
        names = column(f"col{i}{j}-", X0 + GAP * i, Y0 + GAPY * j, n, ORANGE if (i, j) == LIT else PALE)
        parts += names
        lit += names if (i, j) == LIT else []
    body = []
    bx, by = -1.00, -0.72                                   # the whole body, on the left
    for (i, j), n in HEIGHTS.items():
        body += column(f"body{i}{j}-", bx + B * i, by + B * j, n, ORANGE, 0.0)
    assert len(body) == len(parts) == sum(HEIGHTS.values()) == 8
    n, x, y = HEIGHTS[LIT], X0 + GAP * LIT[0], Y0 + GAPY * LIT[1]
    S.box("shadow-back", (x, WY - 0.002, 0.03 + B * n / 2), (B, 0.004, B * n), COAL, bevel=0)
    S.box("shadow-left", (WX + 0.002, y, 0.03 + B * n / 2), (0.004, B, B * n), COAL, bevel=0)
    shadows = ["shadow-back", "shadow-left"]
    C.tla((1.42, 0.20, 0), 1.16, facing=-20, tail=70)
    Y.dress((0.34, 0.32, 0.50))
    print("hand left", Y.reach(-1, (1.02, 0.02, 0.86)))
    h = Y.world("tla-hand-1")
    end = Vector((0.80, 0.16, 1.02))
    S.capsule("pole", h - 0.25 * (end - h), end, 0.012, (0.50, 0.36, 0.24))
    S.capsule("lantern-cord", end, end + Vector((0, 0, -0.06)), 0.005, (0.30, 0.24, 0.20))
    S.cyl("lantern", end + Vector((0, 0, -0.13)), 0.055, 0.13, (1.0, 0.86, 0.46), verts=32)
    for k, z in enumerate((-0.06, -0.20)):
        S.cyl(f"lantern-cap{k}", end + Vector((0, 0, z)), 0.062, 0.016, (0.34, 0.26, 0.22), verts=32)
    C.mac((-1.36, 0.02, 0), 0.60, facing=30, aim_r=(20, 14, 0), mood="proud")
    print("mac hand", Y.reach(1, (-1.06, -0.24, 0.34), "mac"))
    h = Y.world("mac-hand_l")
    S.capsule("charcoal", h + Vector((-0.02, 0, -0.02)), h + Vector((0.05, -0.03, 0.05)), 0.012, COAL)
    every = parts + body + shadows
    return {"every": every, "over": every, "bare": every, "least": {n: 0.0 for n in every} | {"shadow-back": 0.5, "shadow-left": 0.4} | {n: 0.6 for n in lit},
            "out": {"blocksOfTheBody": len(body), "blocksOfTheColumns": len(parts), "columns": len(HEIGHTS), "litColumnBlocks": n, "shadowsOfTheLitColumn": 2, "heights": {f"{i},{j}": v for (i, j), v in HEIGHTS.items()}}}


if __name__ == "__main__":
    C.SKY = (0.30, 0.28, 0.42)
    hero.run(NAME, build, ((0.95, -4.1, 2.35), (0.02, 0.1, 0.34), 37), (-0.2, -0.6, 0.75), size=hero.SCENE)
