"""Block-out for scene-1 of `anning-erdos`: three pegs with the distances 3, 4 and 5, and every other place in the plane at a whole distance from all three.

The program finds the places as the page does: one quadratic equation for each pair of differences (k, m). There are only three.
A place is good for the three pegs, but two places need not be a whole distance apart.

    blender-python lean/art/tools/blockout_anning_erdos_scene_1.py OUT_DIR [--draft]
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

NAME, U = "anning-erdos-scene-1", 0.27
A, B, D = (0, 0), (3, 0), (0, 4)


def places():
    """All points of the plane at whole distances from the three pegs: P = v + r u, and |P| = r."""
    found = set()
    for k in range(-3, 4):
        for m in range(-4, 5):
            v, u = ((9 - k * k) / 6, (16 - m * m) / 8), (k / 3, m / 4)
            a, b, c = u[0] ** 2 + u[1] ** 2 - 1, 2 * (u[0] * v[0] + u[1] * v[1]), v[0] ** 2 + v[1] ** 2
            if abs(a) < 1e-12:
                roots = [-c / b] if abs(b) > 1e-12 else []
                assert roots or c > 1e-9, "never only 0 = 0"
            else:
                q = b * b - 4 * a * c
                roots = [] if q < -1e-9 else [(-b + s * math.sqrt(max(q, 0))) / (2 * a) for s in (1, -1)]
            for r in roots:
                p = (v[0] + r * u[0], v[1] + r * u[1])
                d = [math.dist(p, t) for t in (A, B, D)]
                if r > -1e-6 and all(abs(x - round(x)) < 1e-6 for x in d):
                    found.add((round(p[0], 5) + 0.0, round(p[1], 5) + 0.0))
    return sorted(found)


def peg(name, p, h, colour):
    x, y = U * p[1], -U * p[0] + 0.05                       # the drawing of the page, turned by a quarter
    Y.lathe(name, (x, y, 0.0), [(0.0, 0.0), (0.030, 0.0), (0.028, h - 0.03), (0.042, h - 0.02), (0.042, h), (0.028, h + 0.008), (0.0, h + 0.01)], colour, 24)
    return name


def build():
    every = places()
    assert len(every) == 6 and all(p in every for p in (A, B, D)), every
    others = [p for p in every if p not in (A, B, D)]
    C.start(False)
    S.box("gravel", (0, 0, -0.05), (30, 30, 0.1), (0.70, 0.69, 0.68), bevel=0)
    S.box("base", (0, 2.6, 0.25), (30, 0.2, 0.5), (0.88, 0.80, 0.68), bevel=0.01)
    S.box("glass", (0, 2.66, 2.0), (30, 0.04, 3.4), (0.80, 0.90, 0.90), bevel=0)
    for i in range(-4, 5):
        S.box(f"glass-post{i}", (0.95 * i, 2.58, 1.9), (0.07, 0.08, 3.0), (0.94, 0.94, 0.90), bevel=0.006)
    tall = [peg(f"peg{i}", p, 0.32, (0.62, 0.40, 0.24)) for i, p in enumerate((A, B, D))]
    low = [peg(f"place{i}", p, 0.13, (0.93, 0.80, 0.50)) for i, p in enumerate(others)]
    strings = []
    for i, (p, q) in enumerate(((A, B), (B, D), (D, A))):
        S.capsule(f"string{i}", (U * p[1], -U * p[0] + 0.05, 0.20), (U * q[1], -U * q[0] + 0.05, 0.20), 0.009, (0.76, 0.25, 0.20))
        strings.append(f"string{i}")
    C.tla((-0.72, 0.86, 0), 1.20, facing=14, tail=-70)
    Y.dress((0.24, 0.26, 0.52))
    Y.look_down(-5)
    C.mac((0.78, 0.74, 0), 0.62, facing=-22, aim_r=(118, 10, 0), aim_l=(18, 26, 0), mood="puzzled")
    h = Y.world("mac-hand_r")
    top = h + Vector((-0.05, -0.04, 0.17))
    S.capsule("mallet-stick", h + Vector((0.01, 0, -0.04)), top, 0.012, (0.80, 0.62, 0.40))
    o = S.cyl("mallet", top, 0.045, 0.15, (0.60, 0.40, 0.24), verts=32)
    o.rotation_euler = (0, math.radians(90), math.radians(12))
    things = tall + low + strings
    return {"every": things, "over": things, "bare": things, "least": {}, "out": {"triangle": [3, 4, 5], "otherPlaces": others, "allPlaces": len(every)}}


if __name__ == "__main__":
    C.SKY = (0.82, 0.90, 0.92)
    hero.run(NAME, build, ((0.0, -3.6, 2.9), (0.0, 0.20, 0.34), 40), (-0.6, -0.3, 0.75), size=hero.SCENE)
