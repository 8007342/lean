"""Block-out for scene-1 of `mertens-second`: summation by parts, as two rows that go into each other like a zip.

For the primes 2, 3, 5, 7, 11, 13: a ribbon is 1 / log p long, and the flagstick beside it is as long as the sum of (log q) / q over the primes q up to p.
Both rows have one scale. The ribbons come from the far edge, longest first; the flagsticks come from the near edge, shortest first.

    blender-python lean/art/tools/blockout_mertens_second_scene_1.py OUT_DIR [--draft]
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

NAME, K, DX, TOP = "mertens-second-scene-1", 0.36, 0.150, 0.60
PRIMES = [2, 3, 5, 7, 11, 13]
RIBBON, FLAG, WOOD = ((0.86, 0.32, 0.22), (0.96, 0.78, 0.30)), (0.22, 0.52, 0.52), (0.50, 0.32, 0.20)


def build():
    down = [1 / math.log(p) for p in PRIMES]
    up = [sum(math.log(q) / q for q in PRIMES if q <= p) for p in PRIMES]
    assert len(down) == len(up) == 6 and all(a > b for a, b in zip(down, down[1:])) and all(a < b for a, b in zip(up, up[1:]))
    C.start(False)
    S.box("slope", (0, 14, -0.1), (60, 32, 0.2), (0.70, 0.70, 0.42), bevel=0)
    for i, (x, r) in enumerate(((-7, 7.0), (6, 8.5))):
        S.sphere(f"far{i}", (x, 22, -5.0), (r, 3, 6.0), ((0.82, 0.76, 0.52), (0.78, 0.74, 0.50))[i])
    far, near = 0.31, -0.19
    assert all(K * (a + b) > far - near + 0.05 for a, b in zip(down, up)), "each ribbon goes in between the flagsticks beside it"
    S.box("bench-top", (0, 0.04, TOP - 0.03), (2.55, 1.02, 0.06), WOOD, bevel=0.012)
    for x in (-1.1, 1.1):
        S.box(f"bench-leg{x}", (x, 0.04, (TOP - 0.06) / 2), (0.10, 0.84, TOP - 0.06), (0.42, 0.27, 0.17), bevel=0.01)
    ribbons, flags = [], []
    x0 = -DX * 5.5
    for i, (a, b) in enumerate(zip(down, up)):
        x = x0 + 2 * DX * i
        assert far - K * a > -0.44 and near + K * b < 0.52, "all on the bench"
        S.box(f"ribbon{i}", (x, far - K * a / 2, TOP + 0.007), (0.085, K * a, 0.014), RIBBON[i % 2], bevel=0.003)
        ribbons.append(f"ribbon{i}")
        x += DX
        S.capsule(f"flagstick{i}", (x, near, TOP + 0.016), (x, near + K * b, TOP + 0.016), 0.014, (0.88, 0.74, 0.52))
        C.poly(f"flag{i}", [(x + 0.012, near + K * b - 0.002, TOP + 0.022), (x + 0.012, near + K * b - 0.105, TOP + 0.022), (x + 0.085, near + K * b - 0.054, TOP + 0.022)], FLAG, 0.010)
        flags += [f"flagstick{i}", f"flag{i}"]
    C.tla((-0.62, 0.86, 0), 1.16, facing=0, tail=88)
    bpy.data.objects["tla-body"].rotation_euler.x += math.radians(10)
    Y.look_down(-2)
    print("hand left", Y.reach(-1, (x0, far + 0.02, TOP + 0.05)))
    o = S.cyl("hat", (0, 0, 0), 0.24, 0.03, (0.92, 0.78, 0.46), verts=48)
    o.parent, o.location = bpy.data.objects["tla-body"], (0, 0.20, 0.58)
    o.rotation_euler = (math.radians(80), 0, 0)
    C.mac((1.06, 0.10, TOP), 0.48, facing=-34, aim_r=(64, 8, 0), aim_l=(20, 14, 0), mood="proud")
    every = ribbons + flags
    return {"every": every, "least": {n: 0.4 for n in every}, "out": {"primes": PRIMES, "ribbons": 6, "flags": 6, "ribbonLengths": [round(a, 4) for a in down], "flagstickLengths": [round(b, 4) for b in up]}}


if __name__ == "__main__":
    C.SKY = (0.97, 0.87, 0.70)
    hero.run(NAME, build, ((0.0, -2.9, 2.75), (0.0, 0.20, 0.78), 41), (-0.35, -0.6, 0.75), size=hero.SCENE)
