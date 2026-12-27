"""Block-out for scene-1 of `zeta-classical-zero-free`: four flowers are taken out of a round patch of the wall and lie in a row on the stool.

    blender-python lean/art/tools/blockout_zeta_classical_zero_free_scene_1.py OUT_DIR [--draft]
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

NAME, PATCH = "zeta-classical-zero-free-scene-1", (0.10, 1.28, 0.50)


def build():
    C.start(False)
    S.box("grass", (0, -2, -0.1), (30, 14, 0.2), (0.58, 0.66, 0.38), bevel=0)
    flowers, strip = G.wall([PATCH, (-0.9, 1.1, 0.0)], count=24)
    x, z, r = PATCH
    o = S.cyl("patch", (x, G.FRONT - 0.012, z), r, 0.02, (0.52, 0.68, 0.40), verts=96)
    o.rotation_euler = (math.radians(90), 0, 0)
    for i in range(60):                                     # smooth leaves, in rings, all lying the same way
        a, q = i * 2.39996, math.sqrt((i + 0.5) / 60) * (r - 0.07)
        o = S.sphere(f"smooth{i}", (x + q * math.cos(a), G.FRONT - 0.026, z + q * math.sin(a)), (0.062, 0.008, 0.036), (0.57, 0.72, 0.44) if i % 2 else (0.48, 0.64, 0.37))
        o.rotation_euler = (0, -a, 0)
    sx, sy, sz = 0.22, -0.42, 0.46
    S.box("stool", (sx, sy, sz - 0.025), (1.05, 0.34, 0.05), (0.55, 0.38, 0.24), bevel=0.012)
    for a in (-0.44, 0.44):
        for b in (-0.12, 0.12):
            S.box(f"stool-leg{a}{b}", (sx + a, sy + b, (sz - 0.05) / 2), (0.05, 0.05, sz - 0.05), (0.45, 0.30, 0.19), bevel=0.006)
    row = []
    for i in range(4):
        row += G.flower(f"picked{i}", (sx - 0.36 + 0.24 * i, sy - 0.01, sz + 0.012), 0.088, flat=True)
    C.tla((-1.18, -0.30, 0), 1.16, facing=20, tail=-72)
    F.ring("belt", bpy.data.objects["tla-body"], (0, 0, 0.42), 0.235, 0.022, (0.50, 0.34, 0.22))
    print("hand left", Y.reach(1, (-0.74, -0.55, 0.72)))
    h = Y.world("tla-hand1")
    tip = Vector((sx - 0.36, sy - 0.02, sz + 0.10))
    S.capsule("cane", h - 0.28 * (tip - h), tip, 0.013, (0.84, 0.72, 0.42))
    C.mac((1.08, -0.30, 0), 0.66, facing=-34, aim_r=(62, 8, 0), aim_l=(24, 16, 0), mood="proud")
    every = row + flowers + ["patch", "strip"]
    return {"every": every, "over": every, "bare": row + flowers, "least": {**{n: 0.0 for n in flowers}, "patch": 0.0, "strip": 0.4},
            "out": {"pickedFlowers": 4, "flowersInThePatch": 0, "patchIsACircleOfRadius": r, "stripWidths": {str(q): round(G.width(q), 3) for q in (0, 1, 2)}}}


if __name__ == "__main__":
    C.SKY = (0.97, 0.88, 0.72)
    hero.run(NAME, build, ((0.12, -4.6, 1.75), (0.12, 0.3, 0.98), 37), (-0.7, -0.5, 0.5), size=hero.SCENE)
