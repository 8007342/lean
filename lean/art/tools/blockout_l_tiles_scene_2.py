"""Block-out for scene-2 of `l-tiles`: a terrace of 3 by 4 with a pot, three slabs, and two squares that no slab can cover.

11 squares are left without that of the pot, and 11 leaves the remainder 2 after division by 3.

    blender-python lean/art/tools/blockout_l_tiles_scene_2.py OUT_DIR [--draft]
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

import blockout_l_tiles as L  # noqa: E402

NAME, M, N, U, CX, CY, POT = "l-tiles-scene-2", 3, 4, 0.40, -0.12, 0.02, (1, 1)
SLABS = [((0, 2), (0, 3), (1, 2)), ((1, 0), (2, 0), (2, 1)), ((1, 3), (2, 2), (2, 3))]
BARE = [(0, 0), (0, 1)]


def check_numbers():
    on = [q for s in SLABS for q in s]
    assert len(on) == len(set(on)) == 9 and POT not in on, "no overlap, and nothing under the pot"
    assert set(on) | {POT} | set(BARE) == {(r, c) for r in range(M) for c in range(N)} and (M * N - 1) % 3 == len(BARE) == 2
    out = []
    for s in SLABS:                                         # the block of two by two, and the square that is missing in it
        r, c = min(q[0] for q in s), min(q[1] for q in s)
        gone = [i for i, q in enumerate(L.block(r, c)) if q not in s]
        assert len(gone) == 1 and max(q[0] for q in s) == r + 1 and max(q[1] for q in s) == c + 1, "an L"
        out.append((r, c, gone[0]))
    return out


def corner(r, c):
    return CX + (c - N / 2) * U, CY + (M / 2 - r) * U


def slab(name, x, y, d, z, colour, turn=0.0):
    w = math.radians(turn)
    pts = [(x + U * (a * math.cos(w) - b * math.sin(w)), y + U * (a * math.sin(w) + b * math.cos(w))) for a, b in L.outline(d)]
    return Y.prism(name, pts, z, z + 0.07, colour).name


def build():
    T = check_numbers()
    C.start(False)
    Y.ground((0.60, 0.72, 0.44))
    Y.wall(2.9, (0.95, 0.88, 0.74), (0.80, 0.50, 0.34))
    w, d, k = N * U, M * U, 0.08
    bed = [S.box("bed", (CX, CY, 0.010), (w, d, 0.020), L.SAND, bevel=0).name]
    for n, (x, y, a, b) in enumerate(((-w / 2 - k / 2, 0, k, d + 2 * k), (w / 2 + k / 2, 0, k, d + 2 * k), (0, d / 2 + k / 2, w, k), (0, -d / 2 - k / 2, w, k))):
        bed.append(S.box(f"kerb{n}", (CX + x, CY + y, 0.04), (a, b, 0.08), L.KERB, bevel=0.01).name)
    for i in range(1, N):
        bed.append(S.box(f"line-c{i}", (CX - w / 2 + i * U, CY, 0.021), (0.010, d, 0.002), (0.62, 0.52, 0.38), bevel=0).name)
    for i in range(1, M):
        bed.append(S.box(f"line-r{i}", (CX, CY - d / 2 + i * U, 0.021), (w, 0.010, 0.002), (0.62, 0.52, 0.38), bevel=0).name)
    slabs = []
    for i, (r, c, g) in enumerate(T):
        x, y = corner(r + 1, c + 1)
        slabs.append(slab(f"slab{i}", x, y, g, 0.022, L.TONES[i]))
    slabs.append(slab("slab-over", CX + 1.44, CY - 0.52, 1, 0.004, L.MIDDLE, 14))
    px, py = corner(POT[0] + 0.5, POT[1] + 0.5)
    before = set(bpy.data.objects.keys())
    S.pot("the-pot", px, py, 0.022, 0.150, 0.26)
    for j in range(9):
        a = 2 * math.pi * j / 9
        u, v = math.cos(a), math.sin(a)
        C.tube(f"sprout{j}", [(px, py, 0.27), (px + 0.05 * u, py + 0.05 * v, 0.38), (px + 0.12 * u, py + 0.12 * v, 0.42)], 0.026, C.GREEN if j % 2 else C.GREEN_D, [0.6, 1, 0.3])
    pot = [n for n in bpy.data.objects.keys() if n not in before]
    C.tla((1.34, 0.62, 0), 1.04, facing=-24)
    Y.tail_out(1)
    Y.apron((0.86, 0.74, 0.50), (0.92, 0.82, 0.62), hem=(0.78, 0.42, 0.26))
    Y.look_down(-6)
    C.mac((-1.46, 0.10, 0), 0.60, facing=42, aim_r=(20, 14, 0), aim_l=(20, 14, 0), mood="puzzled")
    every = slabs + ["the-pot"]
    more = bed + [n for n in pot if n != "the-pot"]
    return {"every": every, "over": every + more, "bare": every + more, "gap": 40, "least": {"the-pot": 0.35},
            "out": {"squares": [M, N], "potOn": POT, "slabsLaid": SLABS, "slabsBeside": 1, "bareSquares": BARE, "remainder": 2}}


if __name__ == "__main__":
    C.SKY = (0.74, 0.87, 0.95)
    hero.run(NAME, build, ((0.0, -3.4, 3.25), (0.0, 0.10, 0.16), 37, False), (-0.35, -0.45, 0.85), size=hero.SCENE)
