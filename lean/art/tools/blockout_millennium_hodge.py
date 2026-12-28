"""Block-out for the picture of the Hodge page: a far ring-shaped island in a lake, with one closed low wall that runs once round it.

The wall runs along the back of the ring, so one sees that it closes.

    blender-python lean/art/tools/blockout_millennium_hodge.py OUT_DIR [--draft]
"""
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bpy  # noqa: E402,F401  (before mathutils)
import courtyard as Y  # noqa: E402
import lookout as L  # noqa: E402
import scene as S  # noqa: E402

NAME, X0, Y0, R, W, H0 = "millennium-hodge", 2.4, 76.0, 14.0, 4.2, 0.8
WATER, GREEN, SAND, WALL = (0.46, 0.66, 0.80), (0.48, 0.66, 0.44), (0.92, 0.85, 0.66), (0.84, 0.78, 0.70)


def ring(name, r, w, h, z, color, n=128, m=16):
    """A flat half torus: r is the radius of its middle line, w its half width and h its height."""
    v = []
    for i in range(n):
        a = 2 * math.pi * i / n
        for j in range(m + 1):
            b = math.pi * j / m
            q = r + w * math.cos(b)
            v.append((X0 + q * math.cos(a), Y0 + q * math.sin(a), L.LAND + z + h * math.sin(b)))
    k = m + 1
    f = [(i * k + j, ((i + 1) % n) * k + j, ((i + 1) % n) * k + j + 1, i * k + j + 1) for i in range(n) for j in range(m)]
    return Y.mesh(name, v, f, color).name


def build():
    L.ground()
    L.flat("lake", [(X0 + 25 * math.cos(2 * math.pi * i / 96), Y0 + 1 + 22 * math.sin(2 * math.pi * i / 96)) for i in range(96)], WATER, 0.02)
    ring("beach", R, W + 0.45, 0.25, 0.03, SAND)
    island = ring("island", R, W, H0, 0.05, GREEN)
    n, stones = 72, []                                      # the wall: 72 stones, each beside the next, and the last beside the first
    for i in range(n):
        a = 2 * math.pi * (i + 0.5) / n
        stones.append(S.box(f"stone{i}", (X0 + R * math.cos(a), Y0 + R * math.sin(a), L.LAND + H0 + 0.27), (0.5, 2 * math.pi * R / n * (0.99 if i % 2 else 0.93), 0.6), WALL, rot=(0, 0, math.degrees(a)), bevel=0.04).name)
    assert R - W > 3, "the hole of the ring is wide open"
    L.friends((X0, Y0, L.LAND))
    assert island                                           # lake, beach and island are for the painter
    return {"every": [island], "over": stones, "bare": stones, "least": {island: 0.4}, "out": {"islands": 1, "holes": 1, "walls": 1, "stones": n}}


if __name__ == "__main__":
    L.run(NAME, build)
