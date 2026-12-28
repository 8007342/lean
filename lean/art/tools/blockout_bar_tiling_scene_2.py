"""Block-out for scene-2 of `bar-tiling`: one tiling as six bars and as six sets of four squares.

The board has 4 rows and 6 columns, a bar covers 4 squares. Left: the bars as things with a place and a direction. Right: each square lies in exactly one
set (CanTile in Defs/BarTiling.lean; canTile_iff in Bars/Colours.lean says that both are the same).

    blender-python lean/art/tools/blockout_bar_tiling_scene_2.py OUT_DIR [--draft]
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import bpy  # noqa: E402,F401  (before mathutils)
import blockout_classics as C  # noqa: E402
import courtyard as Y  # noqa: E402
import hero  # noqa: E402
import scene as S  # noqa: E402

NAME, R, K, M, U, X, MID = "bar-tiling-scene-2", 4, 6, 4, 0.224, 0.79, -0.34
WOOD, FRAME, FLOOR = (0.80, 0.58, 0.36), (0.42, 0.30, 0.22), (0.30, 0.27, 0.27)
COLOUR = ((0.84, 0.32, 0.26), (0.96, 0.74, 0.30), (0.36, 0.62, 0.40), (0.28, 0.48, 0.76), (0.62, 0.42, 0.70), (0.93, 0.90, 0.82))


def bars():
    B = [(r, 0, 0, 1) for r in range(R)] + [(0, c, 1, 0) for c in (4, 5)]     # (row, column, step down, step right)
    sets = [{(r + i * a, c + i * b) for i in range(M)} for r, c, a, b in B]
    cells = [(r, c) for r in range(R) for c in range(K)]
    assert all(sum(p in s for s in sets) == 1 for p in cells) and sum(map(len, sets)) == R * K == 24 and len(B) == 6, "every square is covered once"
    assert R % M == 0, "4 divides the number of rows"
    return B, sets


def build():
    B, sets = bars()
    C.start(False)
    Y.ground((0.76, 0.70, 0.62))
    at = lambda s, r, c: (s * X + (c - (K - 1) / 2) * U, MID + ((R - 1) / 2 - r) * U)
    base = []
    for s in (-1, 1):
        w, h = K * U, R * U
        base.append(S.box(f"board{s}", (s * X, MID, 0.010), (w + 0.02, h + 0.02, 0.020), FLOOR, bevel=0).name)
        for t in (-1, 1):
            base.append(S.box(f"edge-x{s}{t}", (s * X + t * (w / 2 + 0.024), MID, 0.03), (0.036, h + 0.084, 0.06), FRAME, bevel=0.005).name)
            base.append(S.box(f"edge-y{s}{t}", (s * X, MID + t * (h / 2 + 0.024), 0.03), (w + 0.084, 0.036, 0.06), FRAME, bevel=0.005).name)
    left, right = [], []
    for i, ((r, c, a, b), cells) in enumerate(zip(B, sets)):
        p, q = at(-1, r, c), at(-1, r + (M - 1) * a, c + (M - 1) * b)
        left.append(S.box(f"bar{i}", ((p[0] + q[0]) / 2, (p[1] + q[1]) / 2, 0.050), (abs(p[0] - q[0]) + U - 0.018, abs(p[1] - q[1]) + U - 0.018, 0.060), WOOD, bevel=0.012).name)
        right += [S.box(f"tile{i}-{r_}{c_}", (*at(1, r_, c_), 0.034), (U - 0.022, U - 0.022, 0.028), COLOUR[i], bevel=0.005).name for r_, c_ in sorted(cells)]
    assert len(left) == 6 and len(right) == 24
    C.mac((-1.30, 1.12, 0), 0.60, facing=22, aim_r=(20, 14, 0), aim_l=(20, 14, 0), mood="curious")
    C.tla((1.40, 1.06, 0), 0.92, facing=-24)
    Y.tail_out(1)
    Y.look_down(-6)
    every = left + right
    return {"every": every, "over": every + base, "bare": every + base, "gap": 40, "least": {n: 0.85 for n in every},
            "out": {"board": [R, K], "bar": M, "bars": len(left), "tiles": len(right), "coveredOnce": True}}

if __name__ == "__main__":
    hero.run(NAME, build, ((0.0, -2.75, 3.60), (0.0, 0.28, 0.05), 38, False), (-0.4, -0.4, 0.85), size=hero.SCENE)
