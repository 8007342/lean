"""Block-out for scene-1 of `l-tiles`: one slab in the middle takes a square of each quarter without the pot.

The terrace of 8 by 8 and the pot on (2, 5) are those of the hero. The slab in the middle is the first one of its covering.

    blender-python lean/art/tools/blockout_l_tiles_scene_1.py OUT_DIR [--draft]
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


NAME = "l-tiles-scene-1"
CORD = (0.96, 0.94, 0.88)


def build():
    T, _ = L.check_numbers()
    mid, half, U = T[0], L.N // 2, L.U
    part = lambda s: (s[0] >= half, s[1] >= half)
    touched, pot = {part(s) for s in L.squares(mid)}, part(L.HOLE)
    assert len(touched) == 3 and pot not in touched, "one square of each of the three quarters without the pot"
    C.start(False)
    Y.ground(L.SAND)
    Y.wall(2.75, (0.95, 0.88, 0.74), (0.80, 0.50, 0.34))
    h, k, x0, y0 = half * U, 0.07, L.CX, L.CY
    S.box("bed", (x0, y0, 0.006), (2 * h, 2 * h, 0.012), L.DAMP, bevel=0)
    for n, (x, y, a, b) in enumerate(((-h - k / 2, 0, k, 2 * h + 2 * k), (h + k / 2, 0, k, 2 * h + 2 * k), (0, h + k / 2, 2 * h, k), (0, -h - k / 2, 2 * h, k))):
        S.box(f"kerb{n}", (x0 + x, y0 + y, 0.03), (a, b, 0.06), L.KERB, bevel=0.01)
    lines = []
    for i in range(1, L.N):                                 # fine lines in the sand, so that one can count the squares
        d = (i - half) * U
        lines.append(S.box(f"line-c{i}", (x0 + d, y0, 0.0125), (0.008, 2 * h, 0.002), (0.60, 0.49, 0.36), bevel=0).name)
        lines.append(S.box(f"line-r{i}", (x0, y0 + d, 0.0125), (2 * h, 0.008, 0.002), (0.60, 0.49, 0.36), bevel=0).name)
    L.tile("slab", mid, 0.014, (0.86, 0.46, 0.28))
    e, z, cords = h + k + 0.05, 0.085, []
    for n, (a, b) in enumerate((((-e, 0), (e, 0)), ((0, -e), (0, e)))):
        a, b = (x0 + a[0], y0 + a[1]), (x0 + b[0], y0 + b[1])
        S.capsule(f"cord{n}", (*a, z), (*b, z), 0.0105, CORD)
        cords.append(f"cord{n}")
        for m, p in enumerate((a, b)):
            S.capsule(f"peg{n}{m}", (*p, 0), (*p, 0.13), 0.022, (0.55, 0.36, 0.20))
            cords.append(f"peg{n}{m}")
    px, py = L.corner(L.HOLE[0] + 0.5, L.HOLE[1] + 0.5)
    pot = ["the-pot"]
    S.pot("the-pot", px, py, 0.012, 0.098, 0.20)
    for j in range(9):
        a = 2 * math.pi * j / 9
        u, v = math.cos(a), math.sin(a)
        C.tube(f"sprout{j}", [(px, py, 0.20), (px + 0.035 * u, py + 0.035 * v, 0.29), (px + 0.085 * u, py + 0.085 * v, 0.32)], 0.02, C.GREEN if j % 2 else C.GREEN_D, [0.6, 1, 0.3])
    pot += [o.name for o in bpy.data.objects if o.name.startswith(("sprout", "the-pot-"))]
    C.tla((1.34, 0.72, 0), 1.06, facing=-32, tail=62)
    Y.apron((0.86, 0.74, 0.50), (0.92, 0.82, 0.62), hem=(0.78, 0.42, 0.26))
    Y.look_down(-8)
    C.mac((-1.36, 0.28, 0), 0.58, facing=42, aim_r=(20, 14, 0), aim_l=(20, 14, 0), mood="proud")
    every = ["slab"] + cords + pot
    return {"every": ["slab", "the-pot"] + cords, "over": lines + every, "bare": lines + every, "least": {"cord1": 0.5, "the-pot": 0.4},
            "out": {"squares": [8, 8], "slabs": 1, "slabOn": sorted(L.squares(mid)), "potOn": L.HOLE, "quartersTouched": 3}}


if __name__ == "__main__":
    C.SKY = (0.74, 0.87, 0.95)
    hero.run(NAME, build, ((0.0, -3.5, 3.3), (0.0, 0.22, 0.18), 40), (-0.35, -0.45, 0.85), size=hero.SCENE)
