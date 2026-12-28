"""Block-out for scene-2 of `peg-solitaire`: on the French board the three numbers are all even at the start; one marble alone would be 1, 0 and 0.

A marble has the colour of its hole, (r + c) mod 3. The program counts the 37 holes without the middle one. The farther tray shows the start, all in
pairs; the nearer tray shows the end that cannot be reached.

    blender-python lean/art/tools/blockout_peg_solitaire_scene_2.py OUT_DIR [--draft]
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

import blockout_peg_solitaire as P  # noqa: E402

NAME, D, PAIR, ROW, CX = "peg-solitaire-scene-2", 0.128, 0.292, 0.185, -0.18
GLASS = ((0.42, 0.62, 0.92), (0.95, 0.66, 0.30), (0.50, 0.80, 0.52))
GROOVE = ((0.24, 0.31, 0.46), (0.45, 0.32, 0.22), (0.25, 0.39, 0.29))


def count():
    wide = [(2, 4), (1, 5), (0, 6), (0, 6), (0, 6), (1, 5), (2, 4)]
    H = [(r, c) for r, (a, b) in enumerate(wide) for c in range(a, b + 1)]
    assert len(H) == 37
    n = [sum((r + c) % 3 == k for r, c in H if (r, c) != (3, 3)) for k in range(3)]
    assert n == [12, 12, 12]
    for k in range(3):                                      # a jump gives one marble to the colour k and takes one from each of the others
        after = [x + (1 if i == k else -1) for i, x in enumerate(n)]
        assert all((x - y) % 2 == 1 for x, y in zip(after, n)), "all three numbers change from even to odd, or back"
    end = [1, 0, 0]
    assert len({x % 2 for x in n}) == 1 and len({x % 2 for x in end}) == 2, "alike at the start, not alike at the end"
    return n, end


def tray(name, y, numbers):
    w, h = 6 * PAIR + 0.12, 3 * ROW + 0.10
    base = [S.box(name, (CX, y, 0.035), (w, h, 0.07), P.STONE_D, bevel=0.015).name]
    marbles = []
    for k, n in enumerate(numbers):
        ry = y + (1 - k) * ROW
        for j in range(6):                                  # a trough for each pair
            x = CX + (j - 2.5) * PAIR
            base.append(S.box(f"{name}-trough{k}{j}", (x, ry, 0.071), (PAIR - 0.026, ROW - 0.035, 0.006), GROOVE[k], bevel=0).name)
        for i in range(n):
            x = CX + (i // 2 - 2.5) * PAIR + (-1, 1)[i % 2] * D / 2
            m = S.sphere(f"{name}-marble{k}-{i:02d}", (x, ry, 0.074 + 0.46 * D), (0.46 * D,) * 3, GLASS[k]).name
            S.sphere(f"{name}-glint{k}-{i:02d}", (x + 0.016, ry - 0.020, 0.074 + 0.84 * D), (0.011, 0.009, 0.007), (1.0, 0.95, 0.82))
            marbles.append(m)
            base.append(f"{name}-glint{k}-{i:02d}")
    return base, marbles


def build():
    n, end = count()
    C.start(False)
    S.box("ground", (0, 1.5, -0.5), (16, 14, 0.1), P.FLOOR, bevel=0)
    P.rim(3.75, 2.42, 7.0)
    S.cyl("basin", (0, 3.75, -0.40), 2.44, 0.02, P.STONE_D, verts=96)
    a, start = tray("start", 0.42, n)
    b, last = tray("last", -0.46, end)
    assert len(start) == 36 and len(last) == 1
    C.mac((-1.50, -0.06, 0), 0.56, facing=44, aim_r=(20, 14, 0), aim_l=(20, 14, 0), mood="curious")
    C.tla((1.44, 0.26, 0), 0.94, facing=-24)
    Y.tail_out(1)
    Y.dress((0.62, 0.50, 0.74))
    Y.look_down(-6)
    marbles = start + last
    return {"every": marbles, "over": marbles + a + b, "bare": marbles + a + b, "gap": 40, "least": {m: 0.4 for m in marbles},
            "out": {"board": "French, 37 holes, the middle one empty", "start": n, "end": end, "pairsInEachRow": 6}}


if __name__ == "__main__":
    C.SKY = (0.26, 0.28, 0.46)
    hero.run(NAME, build, ((0.02, -2.9, 3.75), (0.02, 0.12, 0.10), 38, False), (0.5, -0.2, 0.85), size=hero.SCENE)
