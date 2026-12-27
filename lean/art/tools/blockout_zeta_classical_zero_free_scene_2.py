"""Block-out for scene-2 of `zeta-classical-zero-free`: 3 + 4 cos x + cos 2x is never below 0, as a beam with weights.

Three, four and one equal weights hang from three hooks. The beam lies on two brackets: it can go up, and it cannot go down.

    blender-python lean/art/tools/blockout_zeta_classical_zero_free_scene_2.py OUT_DIR [--draft]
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
import garden_wall as G  # noqa: E402
import hero  # noqa: E402
import scene as S  # noqa: E402

NAME, WEIGHTS = "zeta-classical-zero-free-scene-2", (3, 4, 1)


def build():
    low = min(3 + 4 * math.cos(math.radians(d / 10)) + math.cos(math.radians(d / 5)) for d in range(3601))
    assert -1e-9 < low < 1e-9 and 3 + 4 * math.cos(math.pi) + math.cos(2 * math.pi) == 0
    C.start(False)
    S.box("grass", (0, -2, -0.1), (30, 14, 0.2), (0.58, 0.66, 0.38), bevel=0)
    bz, by, xs = 1.72, 0.52, (-0.52, 0.06, 0.64)
    flowers, strip = G.wall([(x, 1.35, 0.42) for x in xs], count=20, seed=9)
    S.box("beam", (0.06, by, bz), (1.62, 0.09, 0.10), (0.56, 0.38, 0.23), bevel=0.012)
    for k, x in enumerate((-0.66, 0.78)):                   # the brackets on the wall, under the beam
        S.box(f"bracket{k}", (x, (by + G.FRONT) / 2 - 0.03, bz - 0.068), (0.07, G.FRONT - by + 0.13, 0.036), (0.30, 0.31, 0.36), bevel=0.006)
        S.capsule(f"strut{k}", (x, by + 0.02, bz - 0.08), (x, G.FRONT - 0.01, bz - 0.34), 0.014, (0.30, 0.31, 0.36))
    weights, hooks = [], []
    y = by - 0.075
    for j, (x, n) in enumerate(zip(xs, WEIGHTS)):
        C.tube(f"hook{j}", [(x, y, bz + 0.045), (x, y - 0.012, bz - 0.02), (x, y, bz - 0.12)], 0.012, (0.30, 0.31, 0.36))
        S.capsule(f"chain{j}", (x, y, bz - 0.10), (x, y, bz - 0.12 - 0.185 * (n - 1) - 0.02), 0.007, (0.30, 0.31, 0.36))
        hooks += [f"hook{j}", f"chain{j}"]
        for i in range(n):
            z = bz - 0.20 - 0.185 * i
            Y.lathe(f"weight{j}{i}", (x, y, z - 0.065), [(0, 0), (0.088, 0), (0.094, 0.012), (0.094, 0.10), (0.08, 0.118), (0.03, 0.124), (0, 0.124)], (0.88, 0.68, 0.32), 40)
            weights.append(f"weight{j}{i}")
    C.tla((-1.18, -0.20, 0), 1.08, facing=20, tail=-72)
    F.ring("belt", bpy.data.objects["tla-body"], (0, 0, 0.42), 0.235, 0.022, (0.50, 0.34, 0.22))
    print("hand left", Y.reach(1, (-0.74, -0.42, 0.74)))
    h = Y.world("tla-hand1")
    tip = Vector((xs[0] - 0.13, by - 0.10, 1.40))
    S.capsule("cane", h - 0.25 * (tip - h), tip, 0.013, (0.84, 0.72, 0.42))
    C.mac((0.86, 0.02, 0), 0.68, facing=-24, aim_r=(24, 16, 0), aim_l=(24, 16, 0), mood="curious")
    print("mac hand", Y.reach(-1, (0.66, -0.02, 0.62), "mac"))
    every = weights + ["beam"]
    return {"every": every, "over": every + hooks + ["bracket0", "bracket1", "strip"] + flowers, "bare": weights + hooks + flowers, "least": {n: 0.85 for n in weights},
            "out": {"hooks": 3, "weights": WEIGHTS, "beamIsLevel": True, "leastValueOfTheSum": 0, "at": "180 degrees"}}


if __name__ == "__main__":
    C.SKY = (0.97, 0.88, 0.72)
    hero.run(NAME, build, ((0.10, -4.6, 1.55), (0.10, 0.3, 1.02), 37), (-0.7, -0.5, 0.5), size=hero.SCENE)
