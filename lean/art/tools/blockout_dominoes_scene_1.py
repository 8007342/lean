"""Block-out for scene-1 of `dominoes`: the tray of 4 by 6 with four holes. As many dark as light squares are left, and the corner has no neighbour.

The holes are read from lean/figures/dominoes-four.html. Row 0 is the far row, column 0 is on the left. Each bowl has 10 pebbles, one for each square of its colour.

    blender-python lean/art/tools/blockout_dominoes_scene_1.py OUT_DIR [--draft]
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


import re  # noqa: E402

import blockout_dominoes as D  # noqa: E402

NAME, M, N, U, CX, CY = "dominoes-scene-1", 4, 6, 0.29, -0.05, 0.02


def check_numbers():
    label = re.search(r'aria-label="([^"]*)"', open(os.path.join(HERE, "../../figures/dominoes-four.html")).read()).group(1)
    H = [(int(a), int(b)) for a, b in re.findall(r"\((\d), (\d)\)", label.split(". The corner")[0])]
    left = {(r, c) for r in range(M) for c in range(N)} - set(H)
    assert set(H) == {(0, 1), (1, 0), (1, 1), (0, 2)} and (0, 0) in left
    count = [sum((r + c) % 2 == k for r, c in left) for k in (0, 1)]
    assert count == [10, 10] and not {(0, 1), (1, 0)} & left, "equal numbers, and no neighbour for the corner"
    return H, left


def at(r, c, z):
    return Vector((CX + (c - (N - 1) / 2) * U, CY + ((M - 1) / 2 - r) * U, z))


def build():
    H, left = check_numbers()
    C.start(False)
    Y.ground((0.74, 0.68, 0.60))
    S.box("step", (0, 0.55, 0.045), (4.8, 3.2, 0.09), D.STEP, bevel=0.02)
    S.box("wall", (0, 2.75, 1.5), (12, 0.3, 3.0), (0.95, 0.86, 0.70), bevel=0)
    S.box("door-frame", (0.2, 2.59, 1.1), (1.7, 0.06, 2.2), D.STEP_D, bevel=0.01)
    S.box("door", (0.2, 2.55, 1.05), (1.46, 0.06, 2.1), D.PINE, bevel=0.01)
    w, d, t = N * U, M * U, 0.07
    tray = [S.box("tray", (CX, CY, 0.125), (w + 2 * t, d + 2 * t, 0.07), D.WOOD, bevel=0.012).name]
    for s in (-1, 1):
        tray.append(S.box(f"tray-x{s}", (CX + s * (w + t) / 2, CY, 0.175), (t, d + 2 * t, 0.10), D.WOOD, bevel=0.012).name)
        tray.append(S.box(f"tray-y{s}", (CX, CY + s * (d + t) / 2, 0.175), (w, t, 0.10), D.WOOD, bevel=0.012).name)
    squares = []
    for r in range(M):
        for c in range(N):
            p, hole = at(r, c, 0.170), (r, c) in H
            S.box(f"sq{r}{c}", (p.x, p.y, 0.1625 if hole else 0.170), (U, U, 0.008 if hole else 0.03), D.PIT if hole else D.LIGHT if (r + c) % 2 else D.DARK, bevel=0)
            squares.append(f"sq{r}{c}")
    p = at(0, 0, 0.186)                                     # the frame round the corner, as on the page
    ring = []
    for i, (x, y, a, b) in enumerate(((0, 1, U, 0.022), (0, -1, U, 0.022), (1, 0, 0.022, U), (-1, 0, 0.022, U))):
        q = (U - 0.022) / 2
        ring.append(S.box(f"ring{i}", p + Vector((x * q, y * q, 0)), (a, b, 0.006), (0.97, 0.76, 0.28), bevel=0).name)
    corner = at(0, 0, 0)
    C.mac((corner.x - 0.56, corner.y + 0.10, 0.09), 0.62, facing=20, aim_r=(20, 14, 0), mood="puzzled")
    m = Vector((corner.x - 0.02, corner.y + 0.12, 0.50))
    S.box("domino", m, (2 * U - 0.075, U - 0.075, 0.056), D.WALNUT, bevel=0.02)
    print("mac hand", Y.reach(1, m + Vector((-U + 0.05, -0.05, 0.0)), "mac"))
    C.tla((0.62, CY + d / 2 + 0.50, 0.09), 1.02, facing=-12, tail=-66)
    Y.dress((0.93, 0.88, 0.78))
    Y.waistcoat(D.PINE, (0.28, 0.48, 0.38))
    Y.look_down(-10)
    bowls, pebbles = [], []
    for k, (col, y) in enumerate((((0.16, 0.28, 0.22), 0.26), ((0.98, 0.95, 0.86), -0.26))):
        c = Vector((CX + w / 2 + 0.42, CY + y, 0.09))
        Y.bowl(f"bowl{k}", c, 0.19, (0.70, 0.45, 0.30))
        spots = [(0.045 * math.cos(2 * math.pi * i / 3), 0.045 * math.sin(2 * math.pi * i / 3)) for i in range(3)] + [(0.118 * math.cos(2 * math.pi * i / 7), 0.118 * math.sin(2 * math.pi * i / 7)) for i in range(7)]
        assert len(spots) == 10
        for i, (x, y) in enumerate(spots):
            S.sphere(f"pebble{k}-{i}", c + Vector((x, y, 0.082 + 0.012 * (i > 2))), (0.032, 0.032, 0.022), col)
            pebbles.append(f"pebble{k}-{i}")
    bowls = [o.name for o in bpy.data.objects if o.name.startswith("bowl")]
    every = tray + squares + ring + ["domino"] + bowls + pebbles
    return {"every": squares + ["domino"] + pebbles, "over": every, "bare": every, "held": [(1, "mac")], "least": {n: 0.6 if n == "sq00" else 0.75 for n in squares + pebbles},
            "out": {"rows": M, "columns": N, "holes": H, "darkLeft": 10, "lightLeft": 10, "pebbles": [10, 10], "dominoes": 1}}


if __name__ == "__main__":
    C.SKY = (0.95, 0.86, 0.70)
    hero.run(NAME, build, ((0.05, -3.5, 3.0), (0.05, 0.30, 0.28), 39), (-0.45, -0.4, 0.8), size=hero.SCENE)
