"""Block-out for the hero of `liouville-space`: seven posts in a row across a perfectly flat lake, and on each a white ring at one height.

The height of the rings is the value of the function at seven places: bounded and in balance, so everywhere the same.

    blender-python lean/art/tools/blockout_liouville_space.py OUT_DIR [--draft]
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

NAME, N, DX, X0, ROW, RING = "liouville-space", 7, 0.52, -1.02, 1.4, 0.98
WATER, SHORE, POST, WHITE, PIER = (0.70, 0.76, 0.80), (0.50, 0.58, 0.60), (0.42, 0.33, 0.27), (0.99, 0.99, 0.98), (0.56, 0.44, 0.34)


def build():
    C.start(False)
    S.box("water", (0, 40, -0.05), (260, 110, 0.1), WATER, bevel=0)                         # one plain level surface
    for i, (x, r, h) in enumerate(((-40, 34, 8), (6, 40, 10.5), (50, 36, 8.5))):
        S.sphere(f"hill{i}", (x, 100, -1.0), (r, 5, h), (SHORE, (0.56, 0.64, 0.66))[i % 2])
    every = []
    for k in range(N):
        x = X0 + DX * k
        S.cyl(f"post{k}", (x, ROW, 0.62), 0.055, 1.24, POST, verts=32)
        S.cyl(f"ring{k}", (x, ROW, RING), 0.068, 0.10, WHITE, verts=32)
        every += [f"post{k}", f"ring{k}"]
    assert len({round(Y.world(f"ring{k}").z, 9) for k in range(N)}) == 1, "one height for all rings"
    for i in range(9):                                      # the pier, on the left
        S.box(f"plank{i}", (-1.95, -1.30 + 0.24 * i, 0.16), (1.50, 0.22, 0.05), PIER if i % 2 else (0.60, 0.48, 0.37), bevel=0.008)
    for i, (x, y) in enumerate(((-1.26, -1.0), (-1.26, 0.55))):
        S.cyl(f"pile{i}", (x, y, 0.06), 0.06, 0.34, (0.40, 0.31, 0.25))
    C.tla((-1.60, 0.10, 0.185), 0.98, facing=22)
    Y.tail_out(-1)
    Y.dress((0.86, 0.80, 0.78))
    a = [math.radians(-70 + 320 * i / 30) for i in range(31)]
    mx, my = 1.99, -0.10
    Y.prism("pad", [(mx, my)] + [(mx + 0.25 * math.cos(t), my + 0.25 * math.sin(t)) for t in a], 0.002, 0.016, (0.38, 0.58, 0.40), bevel=0)
    C.mac((mx, my, 0.016), 0.54, facing=-26, aim_r=(20, 14, 0), aim_l=(20, 14, 0), mood="curious")
    return {"gap": 40, "every": every, "out": {"posts": N, "rings": N, "heightOfEveryRing": RING, "water": "one level surface"}}


if __name__ == "__main__":
    C.SKY = (0.98, 0.87, 0.78)
    hero.run(NAME, build, ((0.0, -4.7, 1.75), (0.0, 0.5, 0.78), 36), (-0.6, 0.2, 0.8))
