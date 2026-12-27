"""Block-out for the hero of `zeta-zero-free-region`: a long flower bed with a bare strip along its right edge.

    blender-python lean/art/tools/blockout_zeta_zero_free_region.py OUT_DIR [--draft]

The way into the picture is the height t. The bed is the critical strip, from 0 on the left to 1 on the right. The strip gets narrower, and its width never comes to 0.
It is not to scale: the strip of the theorem, c / (log t)^9, gets thinner much faster. The real zeros mirror each other in the middle line of the bed, so every flower
beside the middle line has a partner on the other side, and the left edge has a bare strip as well. The places of the flowers are invented; they show no real zero.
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

import random  # noqa: E402

NAME, L, R, NEAR, FAR = "zeta-zero-free-region", -1.55, 1.25, -1.9, 24.0
EARTH, RAKED, GRASS, WHITE, MIST = (0.36, 0.26, 0.20), (0.62, 0.49, 0.37), (0.60, 0.70, 0.50), (0.99, 0.98, 0.96), (0.95, 0.86, 0.87)
KNOTS = [(-1.9, 0.80), (1.6, 0.60), (4.0, 0.50), (7.0, 0.42), (11.0, 0.36), (17.0, 0.31), (24.0, 0.28)]


def width(y):
    for (a, u), (b, v) in zip(KNOTS, KNOTS[1:]):
        if a <= y <= b:
            return u + (v - u) * (y - a) / (b - a)
    raise ValueError(y)


def check_numbers():
    w = [v for _, v in KNOTS]
    assert all(b < a for a, b in zip(w, w[1:])) and w[-1] > 0.25, "thinner, and never closed"


def build():
    check_numbers()
    C.start(False)
    C.SKY = MIST                                            # the mist is the background
    S.box("grass", (0, FAR - 24.9, -0.2), (60, 50, 0.3), GRASS, bevel=0)
    Y.mesh("bed", [(L, NEAR, 0.01), (R, NEAR, 0.01), (R, FAR, 0.01), (L, FAR, 0.01)], [(0, 1, 2, 3)], EARTH)
    v = [p for y, w in KNOTS for p in ((R - w, y, 0.022), (R, y, 0.022))]
    Y.mesh("strip", v, [(2 * i, 2 * i + 1, 2 * i + 3, 2 * i + 2) for i in range(len(KNOTS) - 1)], RAKED)
    for s, x in ((-1, L - 0.05), (1, R + 0.05)):            # the edging boards of the bed
        S.box(f"edge{s}", (x, (NEAR + FAR) / 2, 0.03), (0.07, FAR - NEAR, 0.12), (0.52, 0.38, 0.26), bevel=0.01)
    rnd, mid, spots = random.Random(11), (L + R) / 2, []
    y = NEAR + 0.25
    while y < FAR - 1.0:
        half = (R - L) / 2 - width(y) - 0.17
        d = 0.0 if rnd.random() < 0.25 else rnd.uniform(0.16, half)
        spots += [(mid, y)] if d == 0 else [(mid - d, y), (mid + d, y)]
        y += 0.155 + 0.012 * max(0, y)
    flowers = []
    for i, (x, y) in enumerate(spots):
        assert x + 0.09 < R - width(y) and x - 0.09 > L + width(y), "no flower in a bare strip"
        C.tube(f"stem{i}", [(x, y, 0), (x + 0.01, y, 0.08), (x, y, 0.17)], 0.008, C.GREEN_D)
        for s in (-1, 1):
            o = S.sphere(f"leaf{i}{s}", (x + s * 0.035, y, 0.06), (0.045, 0.014, 0.02), C.GREEN)
            o.rotation_euler = (0, -s * 0.6, 0)
        vs, fs = [], []                                     # one white flower: six petals as one object
        for k in range(6):
            a = math.pi * k / 3
            c = Vector((x + 0.036 * math.cos(a), y + 0.036 * math.sin(a) * 0.8, 0.18 + 0.02 * math.sin(a)))
            n0 = len(vs)
            vs += [c + Vector((0.03 * math.cos(t), 0.022 * math.sin(t), 0.018 * math.sin(t))) for t in [2 * math.pi * q / 10 for q in range(10)]]
            fs.append(tuple(range(n0, n0 + 10)))
        Y.mesh(f"flower{i}", vs, fs, WHITE)
        S.sphere(f"heart{i}", (x, y - 0.01, 0.19), (0.017, 0.017, 0.012), (0.98, 0.80, 0.30))
        flowers += [f"flower{i}", f"heart{i}"]
    (ya, wa), (yb, wb) = KNOTS[0], KNOTS[1]      # the garden line, straight, on the inner side of the strip
    a, b = Vector((R - wa, ya, 0.20)), Vector((R - wb, yb, 0.20))
    for n, p in (("peg-near", a), ("peg-far", b)):
        S.capsule(n, (p.x, p.y, 0), (p.x, p.y, 0.26), 0.022, (0.70, 0.50, 0.30))
    S.capsule("cord", a, b, 0.009, (0.97, 0.93, 0.80))
    C.tla((a.x - 0.45, a.y - 0.24, 0), 0.92, facing=16, tail=66)
    Y.look_down(-4)
    print("hands left", Y.reach(1, (a.x, a.y, 0.30)))
    y = 1.2
    C.mac((R - width(y) / 2, y, 0.022), 0.60, facing=-8, aim_r=(28, 12, 0), aim_l=(64, 8, 0), mood="curious")
    h = Y.world("mac-hand_l")
    S.capsule("trowel-grip", h + Vector((0, 0, 0.04)), h + Vector((0.0, -0.05, -0.06)), 0.013, (0.66, 0.46, 0.28))
    S.box("trowel", h + Vector((0.0, -0.075, -0.12)), (0.05, 0.012, 0.11), (0.66, 0.69, 0.72), rot=(20, 0, 0), bevel=0.004)
    every = ["strip", "cord", "peg-near", "peg-far"]
    return {"every": every, "over": ["strip", "cord", "peg-near", "peg-far"], "bare": ["cord", "peg-near", "peg-far"], "least": {"strip": 0.6, "cord": 0.55, "peg-near": 0.4},
            "out": {"flowers": len(spots), "flowersInTheBareStrip": 0, "widths": KNOTS}}


if __name__ == "__main__":
    hero.run(NAME, build, ((0.35, -5.9, 2.7), (0.15, 0.9, 0.30), 35), (-0.5, -0.2, 0.84))
