"""Block-out for scene-2 of `lattice-polygons`: the sine of a turn as one area divided by another, both counted on the net.

The rods are the arrows (2, 1) and (1, 2). The parallelogram on them has the area 3, the square on the first rod has the area 5, so the sine of the
angle between the rods is 3/5 (sin_rat_of_edges in Scherrer/Polygon.lean). The boards lie under the cords, so that the squares of the net can be counted.

    blender-python lean/art/tools/blockout_lattice_polygons_scene_2.py OUT_DIR [--draft]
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

import blockout_lattice_polygons as L  # noqa: E402

NAME, NC, NR, U, CX, CY, Z = "lattice-polygons-scene-2", 10, 8, 0.220, 0.0, -0.25, 0.09
O, A, B = (3, 3), (2, 1), (1, 2)
OCHRE, BLUE = (0.94, 0.72, 0.32), (0.44, 0.62, 0.74)


def area(P):
    return abs(sum(a[0] * b[1] - a[1] * b[0] for a, b in zip(P, P[1:] + P[:1]))) / 2


def boards():
    add = lambda *v: tuple(map(sum, zip(*v)))
    q = (A[1], -A[0])                                       # the first rod after a quarter turn, away from the second one
    para, square = [O, add(O, A), add(O, A, B), add(O, B)], [O, add(O, q), add(O, q, A), add(O, A)]
    n = [a * a + b * b for a, b in (A, B)]
    assert n == [5, 5] and area(para) == A[0] * B[1] - A[1] * B[0] == 3 and area(square) == 5
    sides = [math.dist(a, b) for a, b in zip(square, square[1:] + square[:1])]
    assert max(sides) - min(sides) < 1e-12 and A[0] * q[0] + A[1] * q[1] == 0, "a square on the first rod"
    turn = math.atan2(B[1], B[0]) - math.atan2(A[1], A[0])
    assert abs(math.sin(turn) - 3 / 5) < 1e-12, "the sine is 3/5"
    assert all(0 < c < NC - 1 and 0 < r < NR - 1 for c, r in para + square)
    return para, square


def at(c, r, z=Z):
    return Vector((CX + (c - (NC - 1) / 2) * U, CY + (r - (NR - 1) / 2) * U, z))


def build():
    para, square = boards()
    C.start(False)
    Y.ground((0.74, 0.70, 0.64))
    Y.wall(3.4, (0.95, 0.89, 0.76), (0.72, 0.46, 0.34))
    a, b = at(-0.3, -0.3), at(NC - 0.7, NR - 0.7)
    base = [S.box("net-floor", ((a.x + b.x) / 2, (a.y + b.y) / 2, 0.012), (b.x - a.x, b.y - a.y, 0.02), (0.60, 0.56, 0.51), bevel=0).name]
    for n, (p, q) in enumerate((((a.x, a.y), (b.x, a.y)), ((b.x, a.y), (b.x, b.y)), ((b.x, b.y), (a.x, b.y)), ((a.x, b.y), (a.x, a.y)))):
        base.append(S.box(f"net-frame{n}", ((p[0] + q[0]) / 2, (p[1] + q[1]) / 2, Z / 2), (abs(p[0] - q[0]) + 0.05, abs(p[1] - q[1]) + 0.05, Z + 0.02), L.WOOD, bevel=0.008).name)
    cords = [S.capsule(f"cordc{c}", at(c, -0.3), at(c, NR - 0.7), 0.0075, L.CORD).name for c in range(NC)]
    cords += [S.capsule(f"cordr{r}", at(-0.3, r), at(NC - 0.7, r), 0.0075, L.CORD).name for r in range(NR)]
    flat = []
    for name, P, color in (("parallelogram", para, OCHRE), ("square", square, BLUE)):
        flat.append(Y.prism(name, [tuple(at(*p).xy) for p in P], Z - 0.034, Z - 0.009, color, bevel=0).name)
    rods = [S.capsule(f"rod{i}", at(*O, Z + 0.022), at(O[0] + v[0], O[1] + v[1], Z + 0.022), 0.019, L.BRICK).name for i, v in enumerate((A, B))]
    corners = sorted(set(para + square))
    assert len(corners) == 6
    knobs = [Y.lathe(f"knob{i}", at(*p, Z + 0.004), [(0.0, 0.0), (0.036, 0.0), (0.038, 0.02), (0.030, 0.042), (0.0, 0.046)], L.WEIGHT).name for i, p in enumerate(corners)]
    C.mac((-1.30, 1.16, 0), 0.60, facing=22, aim_r=(20, 14, 0), aim_l=(20, 14, 0), mood="curious")
    C.tla((1.36, 1.04, 0), 0.86, facing=-22)
    Y.tail_out(1)
    Y.look_down(-6)
    head = bpy.data.objects["tla-head"]
    brim, crown = S.cyl("tla-brim", (0, 0, 0), 0.42, 0.025, L.STRAW, verts=64), S.sphere("tla-crown", (0, 0, 0), (0.29, 0.27, 0.19), L.STRAW)
    for o, dz in ((brim, 0.262), (crown, 0.275)):
        o.parent, o.location, o.rotation_euler = head, (0, 0.07 if o is brim else 0.02, dz), (math.radians(14), 0, 0)
    every = rods + flat + knobs + cords
    return {"every": every, "over": every + base, "bare": every + base, "gap": 40, "least": {**{n: 0.45 for n in cords}, **{n: 0.7 for n in rods + ["square"]}, "parallelogram": 0.6},
            "out": {"net": [NC, NR], "rods": [A, B], "parallelogram": para, "square": square, "areas": [3, 5], "sine": "3/5"}}


if __name__ == "__main__":
    hero.run(NAME, build, ((0.0, -2.75, 3.60), (0.0, 0.28, 0.08), 38, False), (-0.2, -0.3, 0.95), size=hero.SCENE)
