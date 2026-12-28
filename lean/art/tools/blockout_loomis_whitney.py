"""Block-out for the hero of `loomis-whitney`: a body of eight blocks hangs in the corner of three boards, with one computed shadow on each board.

It is the body of scene-1. The boards are in the exact layer with the shadows. Asserted: 8 * 8 <= 5 * 6 * 4, the inequality for this body.

    blender-python lean/art/tools/blockout_loomis_whitney.py OUT_DIR [--draft]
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

NAME, B, O, OY, L, LY = "loomis-whitney", 0.24, 0.50, 1.14, 1.65, 1.95      # the body hangs far from the back board, so that it hides no shadow
HEIGHTS = {(0, 1): 1, (1, 1): 2, (2, 1): 3, (1, 0): 1, (2, 0): 1}          # (x, y): number of blocks, as in scene-1; y = 1 is at the back
ORANGE, COAL, CORD = (0.96, 0.52, 0.18), (0.22, 0.22, 0.28), (0.36, 0.27, 0.20)


def build():
    body = {(i, 1 - j, k) for (i, j), n in HEIGHTS.items() for k in range(n)}               # the second number counts from the back wall
    left, back, floor = {(b, c) for a, b, c in body}, {(a, c) for a, b, c in body}, {(a, b) for a, b, c in body}
    assert (len(body), len(floor), len(back), len(left)) == (8, 5, 6, 4) and len(body) ** 2 <= len(floor) * len(back) * len(left)
    C.start(False)
    S.box("court-floor", (0, 0, -0.10), (60, 60, 0.1), (0.50, 0.46, 0.52), bevel=0)
    S.box("court-wall", (-1.8, 7.0, 1.3), (40, 0.3, 2.9), (0.56, 0.48, 0.54), rot=(0, 0, 33), bevel=0)
    boards = [S.box("board-floor", (L / 2, -LY / 2, -0.02), (L, LY, 0.04), (0.90, 0.88, 0.84), bevel=0).name,
              S.box("board-left", (-0.02, -LY / 2, L / 2 - 0.02), (0.04, LY, L + 0.04), (0.97, 0.96, 0.93), bevel=0).name,
              S.box("board-back", (L / 2 - 0.02, 0.02, L / 2 - 0.02), (L + 0.04, 0.04, L + 0.04), (0.94, 0.92, 0.89), bevel=0).name]
    blocks = [S.box(f"block{a}{b}{c}", (O + (a + 0.5) * B, -OY - (b + 0.5) * B, O + (c + 0.5) * B), (B - 0.004,) * 3, ORANGE, bevel=0.008).name for a, b, c in sorted(body)]
    shadows, e = [], 0.004

    def shade(name, cells, at):                             # one object for each shadow, so that it has no lines inside
        v, f = [], []
        for u, w in sorted(cells):
            k = len(v)
            v += [at(u, w), at(u + 1, w), at(u + 1, w + 1), at(u, w + 1)]
            f.append((k, k + 1, k + 2, k + 3))
        Y.mesh(name, v, f, COAL)
        shadows.append(name)

    shade("shadow-left", left, lambda b, c: (e, -OY - b * B, O + c * B))
    shade("shadow-back", back, lambda a, c: (O + a * B, -e, O + c * B))
    shade("shadow-floor", floor, lambda a, b: (O + a * B, -OY - b * B, e))
    a, b = 2, 0                                             # the cord goes up from the tallest column and out of the picture
    S.capsule("cord", (O + (a + 0.5) * B, -OY - (b + 0.5) * B, O + 3 * B), (O + (a + 0.5) * B, -OY - (b + 0.5) * B, 6.0), 0.008, CORD)
    C.mac((-0.80, -1.98, -0.05), 0.60, facing=54, aim_r=(20, 14, 0), aim_l=(20, 14, 0), mood="proud")
    C.tla((2.56, 0.30, -0.05), 1.06, facing=16)
    Y.tail_out(1)
    Y.dress((0.42, 0.40, 0.58))
    every = shadows + boards
    return {"gap": 40, "every": every, "over": every + blocks + ["cord"], "bare": every + blocks + ["cord"], "least": {**{n: 0.95 for n in shadows}, **{n: 0.2 for n in boards}},
            "out": {"blocks": len(body), "squaresOfTheShadows": {"floor": len(floor), "back": len(back), "left": len(left)}, "blocksSquared": len(body) ** 2, "productOfTheShadows": len(floor) * len(back) * len(left)}}


if __name__ == "__main__":
    C.SKY = (0.30, 0.28, 0.42)
    # False: no shadows from the light, only the three computed ones
    hero.run(NAME, build, ((3.44, -4.13, 2.35), (1.19, -0.63, 0.66), 30, False), (0.3, -0.7, 0.65))
