"""Block-out for the hero of `zeta-classical-zero-free`: the whole tall wall, and the bare strip along its right side, thinner and thinner.

The scale of garden_wall.py: the right edge is the line with real part 1, a height z stands for t = 10 ** (1 + z / ZUNIT), and the strip is c / log t wide.
The places of the flowers are invented. The theorem does not say where zeros are, only where there are none.

    blender-python lean/art/tools/blockout_zeta_classical_zero_free.py OUT_DIR [--draft]
"""
import math
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import bpy  # noqa: E402
from mathutils import Vector  # noqa: E402
import blockout_classics as C  # noqa: E402
import courtyard as Y  # noqa: E402
import garden_wall as G  # noqa: E402
import hero  # noqa: E402
import scene as S  # noqa: E402

NAME, TOP, SHOWN, CAM = "zeta-classical-zero-free", 7.0, 4.2, (0.25, -7.6, 2.0)
FRONT, RIGHT = G.FRONT, G.RIGHT


def build():
    C.start(False)
    S.box("grass", (0, 8, -0.1), (60, 34, 0.2), (0.58, 0.66, 0.38), bevel=0)
    for i in range(6):
        S.sphere(f"bush{i}", (3.2 + 1.5 * i, 9.0 + 0.4 * (i % 2), 0.3), (1.2, 0.6, 1.0), (0.46, 0.58, 0.32) if i % 2 else (0.50, 0.62, 0.35))
    S.box("wall", (RIGHT - 5, FRONT + 0.15, TOP / 2), (10, 0.3, TOP), G.LEAF, bevel=0)
    zs = [TOP * i / 60 for i in range(61)]
    ws = [G.width(z) for z in zs]
    assert all(0 < b < a for a, b in zip(ws, ws[1:])), "thinner and thinner, and never closed"
    v = [q for z, w in zip(zs, ws) for q in ((RIGHT - w, FRONT - 0.03, z), (RIGHT, FRONT - 0.03, z))]
    Y.mesh("strip", v, [(2 * i, 2 * i + 1, 2 * i + 3, 2 * i + 2) for i in range(60)], G.BARE)
    S.box("post", (RIGHT + 0.105, FRONT + 0.05, TOP / 2), (0.21, 0.30, TOP), (0.36, 0.25, 0.18), bevel=0.012)     # it marks the line with real part 1, and hides the edge of a painted wall
    rnd = random.Random(11)
    for n, colour in ((0, G.LEAF2), (1, G.LEAF3)):          # leaves over the whole wall, one object for each colour; the strip lies in front of them
        v, f = [], []
        for _ in range(460):
            x, z, a = rnd.uniform(-4.6, RIGHT - 0.10), rnd.uniform(0.10, 5.6), rnd.uniform(-1.2, 1.2)
            k = len(v)
            for i in range(12):
                p, q = 0.095 * math.cos(math.pi * i / 6), 0.054 * math.sin(math.pi * i / 6)
                v.append((x + p * math.cos(a) - q * math.sin(a), FRONT - 0.004 - 0.000004 * k, z + p * math.sin(a) + q * math.cos(a)))
            f.append(tuple(range(k, k + 12)))
        Y.mesh(f"wleaves{n}", v, f, colour)
    tla, mac = Vector((-1.75, -0.35, 0)), Vector((2.62, 0.10, 0))
    keep = [G.behind(CAM, p, r) for p, r in (((tla.x, tla.y, 1.05), 0.98), ((tla.x, tla.y, 0.35), 0.92))]
    flowers, spots = [], []
    while len(spots) < 24:
        x, z = rnd.uniform(-3.2, RIGHT), rnd.uniform(0.3, SHOWN)
        if x + 0.14 < RIGHT - G.width(z) and all(math.hypot(x - a, z - b) > r + 0.30 for a, b, r in keep) and all(math.hypot(x - a, z - b) > 0.55 for a, b in spots):
            spots.append((x, z))
            flowers += G.flower(f"flower{len(spots)}", (x, FRONT - 0.045, z), 0.092)
    assert all(x + 0.092 < RIGHT - G.width(z) for x, z in spots), "no flower in the bare strip"
    C.tla(tla, 1.45, facing=16, head_tilt=-3)
    Y.tail_out(-1)
    Y.look_down(-6)
    C.F.ring("belt", bpy.data.objects["tla-body"], (0, 0, 0.42), 0.235, 0.022, (0.50, 0.34, 0.22))
    C.mac(mac, 0.66, facing=-30, aim_r=(20, 14, 0), aim_l=(20, 14, 0), mood="curious")
    every = ["strip"] + [n for n in flowers if not n.endswith("-heart")]
    return {"gap": 40, "every": every, "over": ["strip", "post"] + flowers, "bare": ["strip", "post"] + flowers,
            "out": {"flowers": len(spots), "flowersInTheStrip": 0, "stripWidths": {str(z): round(G.width(z), 3) for z in (0, 1, 2, 3, 4)}, "law": "c / log t, t = 10 ** (1 + z / 1.25)"}}


if __name__ == "__main__":
    C.SKY = (0.97, 0.88, 0.72)
    hero.run(NAME, build, (CAM, (0.25, 0.8, 1.98), 36), (-0.7, -0.5, 0.5))
