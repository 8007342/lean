"""Block-out for scene-1 of `bar-tiling`: strips four stones wide are pulled away from the board, to the right and to the front. A corner of 2 by 2 stays.

The shades are those of the hero and of the page: row r, column c has the shade (r + c) mod 4.

    blender-python lean/art/tools/blockout_bar_tiling_scene_1.py OUT_DIR [--draft]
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
import blockout_bar_tiling as B  # noqa: E402
import blockout_sperner as P  # noqa: E402

NAME, U, H, APART = "bar-tiling-scene-1", 0.235, 0.09, 0.30


def yard(ground=(0.87, 0.75, 0.55)):
    S.box("ground", (0, 1.0, -0.05), (30, 14, 0.1), ground, bevel=0)
    S.box("wall", (0, 2.9, 0.6), (30, 0.2, 1.2), (0.93, 0.84, 0.68), bevel=0)
    S.box("wall-foot", (0, 2.86, 0.09), (30, 0.2, 0.18), (0.80, 0.52, 0.36), bevel=0)


def build():
    parts = {"corner": [(r, c) for r in range(2) for c in range(2)], "right": [(r, c) for r in range(6) for c in range(2, 6)], "front": [(r, c) for r in range(2, 6) for c in range(2)]}
    assert sorted(q for p in parts.values() for q in p) == [(r, c) for r in range(6) for c in range(6)], "together they are the board"
    count = {n: [sum(B.shade(*q) == i for q in p) for i in range(4)] for n, p in parts.items()}
    assert count == {"corner": [1, 2, 1, 0], "right": [6, 6, 6, 6], "front": [2, 2, 2, 2]}, count
    assert B.shade(0, 1) == B.shade(1, 0)
    C.start(False)
    yard()
    x0, y0, stones = -0.72, 0.80, []
    for n, p in parts.items():
        dx, dy = (APART if n == "right" else 0), (-APART if n == "front" else 0)
        for r, c in p:
            S.box(f"stone{r}{c}", (x0 + U * c + dx, y0 - U * r + dy, H / 2), (U - 0.010, U - 0.010, H), B.SHADE[B.shade(r, c)], bevel=0.008)
            stones.append(f"stone{r}{c}")
    C.tla((-1.32, 0.86, -0.13), 1.14, facing=34, tail=-60)
    P.kneel()
    Y.look_down(-4)
    print("hand left", Y.reach(1, (-0.92, 0.62, 0.16)))
    ex = x0 + U * 5 + APART + U / 2                         # the right edge of the strip
    C.mac((ex + 0.24, 0.16, 0), 0.60, facing=-58, mood="happy")
    print("mac hands", Y.reach(-1, (ex + 0.03, 0.02, 0.12), "mac"), Y.reach(1, (ex + 0.05, 0.30, 0.12), "mac"))
    return {"every": stones, "over": stones, "bare": stones, "least": {n: 0.5 for n in stones}, "out": {"stones": 36, "shades": count, "corner": [2, 2], "strips": [[6, 4], [4, 2]]}}


if __name__ == "__main__":
    C.SKY = (0.96, 0.86, 0.72)
    hero.run(NAME, build, ((0.0, -3.4, 3.0), (0.0, 0.26, 0.24), 38), (0.6, -0.3, 0.7), size=hero.SCENE)
