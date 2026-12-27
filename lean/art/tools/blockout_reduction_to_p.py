"""Block-out for the hero of `reduction-to-p`: a flower card becomes a punched strip, and the strip goes to the answering box.

    blender-python lean/art/tools/blockout_reduction_to_p.py OUT_DIR [--draft]

The strip is one object, with both ends in the picture. Its length is computed along its folds, and it is longer than the card.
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
import postroom as R  # noqa: E402

NAME, CARD = "reduction-to-p", (0.30, 0.24)


def build():
    C.start(False)
    R.room((0.52, 0.66, 0.66), (0.50, 0.44, 0.38))
    R.window(-0.15, 1.78, 1.5, 0.72, (0.74, 0.80, 0.83))
    top1, top2 = R.desk("desk-one", -1.06, 0.0, 1.30, 0.80, 0.84), R.desk("desk-two", 1.16, 0.0, 1.10, 0.80, 0.64)
    xa, xb = -0.46, 0.66                                    # the slide of polished wood
    Y.front("slide", [(xa, top1 - 0.04), (xb, top2 - 0.0), (xb, top2 + 0.03), (xa, top1 + 0.0)], -0.30, 0.10, (0.72, 0.50, 0.30))
    for y in (-0.31, 0.11):
        Y.front(f"slide-rim{y}", [(xa, top1), (xb, top2 + 0.03), (xb, top2 + 0.075), (xa, top1 + 0.045)], y - 0.012, y + 0.012, (0.55, 0.36, 0.21))
    s0, s1, y0, y1, N = -0.62, 0.90, -0.17, -0.03, 240
    ground = lambda x: top1 if x < xa else top2 + 0.03 + (top1 - top2 - 0.03) * (xb - x) / (xb - xa) if x < xb else top2
    line = []
    for i in range(N + 1):
        t = i / N
        amp = 0.075 * min(1, 8 * t, 8 * (1 - t))
        phase = 2 * math.pi * 6 * t
        x = s0 + (s1 - s0) * t - 0.045 * math.sin(2 * phase) * min(1, 8 * t, 8 * (1 - t))
        line.append((x, ground(x) + 0.014 + amp * (1 - math.cos(phase)) / 2 * 1.6))
    length = sum(math.dist(a, b) for a, b in zip(line, line[1:]))
    assert length > 5 * max(CARD), "the strip is longer than the card"
    v = [p for x, z in line for p in ((x, y0, z), (x, y1, z))]
    Y.mesh("strip", v, [(2 * i, 2 * i + 2, 2 * i + 3, 2 * i + 1) for i in range(N)], R.PAPER)
    holes, vs, fs = 0, [], []                               # the holes are one object, a little above and below the paper
    for i in range(5, N - 4, 5):
        if (i * 7) % 3 == 0:
            continue
        (xa_, za), (xb_, zb) = line[i - 1], line[i + 1]
        u = Vector((xb_ - xa_, 0, zb - za)).normalized()
        nrm = Vector((-u.z, 0, u.x))
        y = y0 + (0.035 if holes % 2 else 0.095) + 0.005 * (holes % 3)
        for off in (0.0025, -0.0025):
            n0, m = len(vs), Vector((line[i][0], y, line[i][1])) + off * nrm
            vs += [m + 0.011 * (math.cos(a) * u + math.sin(a) * Vector((0, 1, 0))) for a in [2 * math.pi * q / 10 for q in range(10)]]
            fs.append(tuple(range(n0, n0 + 10)))
        holes += 1
    Y.mesh("holes", vs, fs, (0.20, 0.30, 0.32))
    b = Vector((1.13, 0.02, top2))                          # the answering box, with a slot where the strip arrives
    S.box("answer-box", b + Vector((0, 0, 0.17)), (0.42, 0.40, 0.34), (0.16, 0.44, 0.46), bevel=0.02)
    S.box("slot", b + Vector((-0.212, -0.10, 0.035)), (0.012, 0.20, 0.05), (0.08, 0.14, 0.15), bevel=0)
    S.box("answer-panel", b + Vector((0, -0.203, 0.20)), (0.24, 0.012, 0.20), (0.90, 0.88, 0.80), bevel=0.004)
    o = S.cyl("token", b + Vector((0, -0.215, 0.20)), 0.068, 0.02, (0.22, 0.66, 0.34), verts=40)
    o.rotation_euler = (math.radians(90), 0, 0)
    C.tla((-1.30, 0.70, 0), 1.52, facing=12, aim_r=(24, 14, 0), tail=66)
    Y.look_down(-2)
    print("hands left", Y.reach(1, (-1.12, 0.16, top1 + 0.10)))
    p = Vector((-1.12, 0.06, top1 + 0.135))
    S.box("card", p, (CARD[0], 0.012, CARD[1]), (0.99, 0.98, 0.95), rot=(-10, 0, -6), bevel=0.003)
    for i in range(3):                                      # three pressed flowers
        q = p + Vector((-0.09 + 0.09 * i, -0.014 - 0.009 * i, 0.03 * (-1) ** i))
        for k in range(5):
            a = 2 * math.pi * k / 5 + 0.3
            S.sphere(f"flower{i}{k}", q + Vector((0.021 * math.cos(a), 0, 0.021 * math.sin(a))), (0.014, 0.004, 0.014), ((0.86, 0.36, 0.50), (0.40, 0.44, 0.80), (0.94, 0.66, 0.22))[i])
        S.sphere(f"flower{i}c", q + Vector((0, -0.004, 0)), (0.009, 0.004, 0.009), (0.98, 0.88, 0.50))
    C.mac((-0.64, 0.24, top1), 0.56, facing=6, aim_r=(24, 14, 0), aim_l=(66, 0, 0), mood="curious")
    h = Y.world("mac-hand_l")
    S.capsule("punch", (h.x, h.y - 0.04, top1 + 0.03), (h.x, h.y - 0.04, h.z + 0.07), 0.024, R.BRASS)
    S.sphere("punch-knob", (h.x, h.y - 0.04, h.z + 0.08), (0.042, 0.042, 0.03), R.WOOD_D)
    fl = [f"flower{i}{k}" for i in range(3) for k in (0, 1, 2, 3, 4, "c")]
    every = ["strip", "holes", "token", "card"] + fl
    return {"every": every, "over": ["strip", "holes", "token", "card", "answer-panel"] + fl, "bare": ["strip", "holes", "token", "answer-panel"] + fl,
            "least": {"strip": 0.35, "holes": 0.2, "card": 0.3, **{f: 0.1 for f in fl}},
            "out": {"desks": 2, "cards": 1, "flowers": 3, "strips": 1, "tokens": 1, "lengthOfTheStrip": round(length, 2), "lengthOfTheCard": CARD[0], "holes": holes}}


if __name__ == "__main__":
    hero.run(NAME, build, ((-0.08, -4.2, 2.2), (-0.08, 0.2, 1.03), 40), (-0.3, -0.5, 0.8))
