"""Block-out for scene-1 of `prime-polynomial`: three milestones with one, two and three stripes.

The polynomial is n*n + 1. From n = 1, with the value v = 2, a step of v*v leads to n = 5 with 26 = 2 * 13, and from there a step of 26*26 to n = 681 with
463762 = 2 * 13 * 17837. One stripe is one prime factor. The heights of the stones grow with the logarithm of the value.

    blender-python lean/art/tools/blockout_prime_polynomial_scene_1.py OUT_DIR [--draft]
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


NAME, CHALK = "prime-polynomial-scene-1", (0.93, 0.92, 0.87)
STRIPES = ((0.10, 0.50, 0.48), (0.90, 0.48, 0.22), (0.46, 0.30, 0.62))


def factors(m):
    out, d = [], 2
    while m > 1:
        while m % d == 0:
            out.append(d)
            m //= d
        d += 1
    return out


def check_numbers():
    n, rows = 1, []
    for _ in range(3):
        v = n * n + 1
        rows.append((n, v, factors(v)))
        n += v * v
    assert rows == [(1, 2, [2]), (5, 26, [2, 13]), (681, 463762, [2, 13, 17837])]
    return rows


def build():
    rows = check_numbers()
    C.start(False)
    S.box("grass", (0, 8, -0.15), (40, 30, 0.3), (0.58, 0.70, 0.40), bevel=0)
    S.box("lane", (0, 0.05, 0.004), (40, 1.7, 0.02), (0.82, 0.74, 0.58), bevel=0)
    for i in range(-6, 7):
        S.sphere(f"hedge{i}", (0.62 * i, 1.35, 0.12), (0.44, 0.24, 0.34), C.GREEN_D if i % 2 else C.GREEN)
    for i, (x, r) in enumerate(((-7, 7), (6, 9))):
        S.sphere(f"far{i}", (x, 19, -0.8), (r, 2, 3.0), (0.60, 0.73, 0.52))
    every = []
    for i, ((_, v, fs), x) in enumerate(zip(rows, (-1.12, -0.42, 0.42))):
        h = 0.40 + 0.056 * math.log(v)
        w = 0.13 + 0.33 * h
        S.box(f"stone{i}", (x, 0.1, h / 2), (w, 0.20, h), CHALK, bevel=0.06)
        every.append(f"stone{i}")
        for j in range(len(fs)):                            # the oldest factor is the highest stripe
            S.box(f"stripe{i}{j}", (x, 0.1, h - 0.115 - 0.105 * j), (w + 0.012, 0.212, 0.07), STRIPES[j], bevel=0.012)
            every.append(f"stripe{i}{j}")
    C.mac((1.08, -0.06, 0.015), 0.66, facing=-28, aim_r=(74, 6, 0), aim_l=(20, 14, 0))
    h = Y.world("mac-hand_r")
    tip = Vector((0.42 + 0.23, -0.06, 0.40 + 0.056 * math.log(rows[2][1]) - 0.325))
    S.capsule("brush", h + (h - tip).normalized() * 0.05, h.lerp(tip, 0.72), 0.013, (0.60, 0.42, 0.26))
    S.capsule("brush-head", h.lerp(tip, 0.70), tip, 0.028, STRIPES[2])
    return {"every": every, "least": {"stripe22": 0.5}, "out": {"polynomial": "n*n + 1", "stones": rows, "stripes": [len(f) for _, _, f in rows]}}


if __name__ == "__main__":
    hero.run(NAME, build, ((0.02, -3.4, 1.05), (0.02, 0.1, 0.58), 43), (-0.45, -0.5, 0.75), size=hero.SCENE)
