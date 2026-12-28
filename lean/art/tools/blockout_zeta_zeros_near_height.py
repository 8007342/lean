"""Block-out for the hero of `zeta-zeros-near-height`: lamps on one tall pole, a little closer together the higher they are; a frame round three of them.

The lamps are not single zeros. The count of the zeros up to the height t is close to N(t) = t/2pi log(t/2pi e) + 7/8, and lamp n stands where
N(t) = n - 1/2. So the gaps are the mean gaps of the zeros. The height of the frame is only a picture of a window.

    blender-python lean/art/tools/blockout_zeta_zeros_near_height.py OUT_DIR [--draft]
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

NAME, K, Z0, PX = "zeta-zeros-near-height", 0.060, 0.34, 0.12
YELLOW, TEAL, IRON, WOOD = (1.0, 0.85, 0.36), (0.30, 0.66, 0.66), (0.24, 0.24, 0.34), (0.46, 0.32, 0.22)


def heights(n):
    count = lambda t: t / (2 * math.pi) * math.log(t / (2 * math.pi * math.e)) + 7 / 8
    out = []
    for k in range(1, n + 1):
        lo, hi = 7.0, 400.0
        for _ in range(80):
            mid = (lo + hi) / 2
            lo, hi = (mid, hi) if count(mid) < k - 0.5 else (lo, mid)
        out.append(lo)
    return out


def build():
    t = heights(24)
    gaps = [b - a for a, b in zip(t, t[1:])]
    assert all(b < a for a, b in zip(gaps, gaps[1:])) and abs(t[0] - 14.13) < 1, "closer and closer, and the first is near the first zero"
    C.start(False)
    S.box("lawn", (0, 12, -0.1), (50, 30, 0.2), (0.20, 0.28, 0.32), bevel=0)
    for i in range(-7, 8):
        S.sphere(f"hedge{i}", (1.05 * i, 5.4 + 0.3 * (i % 2), 0.2), (0.85, 0.4, 0.6), (0.15, 0.25, 0.29) if i % 2 else (0.17, 0.28, 0.31))
    S.capsule("pole", (PX, 0.04, 0), (PX, 0.04, 6), 0.032, IRON)
    S.cyl("pole-foot", (PX, 0.04, 0.04), 0.15, 0.08, IRON)
    lamps, at = [], []
    for k, h in enumerate(t):
        z = Z0 + K * (h - t[0])
        if z < 3.4:                                         # the picture ends below this
            S.sphere(f"lamp{k}", (PX, -0.02, z), (0.056,) * 3, YELLOW)
            lamps.append(f"lamp{k}")
            at.append(z)
    assert min(b - a for a, b in zip(at, at[1:])) > 0.125, "no lamp touches the next"
    i = 5                                                   # the frame goes round the lamps 5, 6 and 7
    lo, hi = (at[i - 1] + at[i]) / 2, (at[i + 2] + at[i + 3]) / 2
    inside = [n for n, z in zip(lamps, at) if lo < z < hi]
    assert len(inside) == 3 and all(min(abs(z - lo), abs(z - hi)) > 0.075 for z in at), "three lamps in the frame, and none on its edge"
    frame, w = [], 0.40
    for n, z in (("low", lo), ("high", hi)):
        frame.append(S.box(f"frame-{n}", (PX, -0.10, z), (2 * w + 0.036, 0.04, 0.036), TEAL, bevel=0.004).name)
    for n, x in (("left", -w), ("right", w)):
        frame.append(S.box(f"frame-{n}", (PX + x, -0.10, (lo + hi) / 2), (0.036, 0.04, hi - lo), TEAL, bevel=0.004).name)
    for n, z in (("low", lo), ("high", hi)):                # two clamps hold the frame on the pole
        frame.append(S.box(f"clamp-{n}", (PX, -0.06, z), (0.10, 0.17, 0.062), IRON, bevel=0.006).name)
    shown = [n for n, z in zip(lamps, at) if z < 2.55]
    C.tla((-1.38, 0.10, 0), 1.22, facing=22, head_tilt=-4)
    Y.tail_out(-1)
    Y.look_down(-6)
    g = Vector((1.36, -0.05, 0))
    S.cyl("stool", (g.x, g.y, 0.44), 0.19, 0.045, WOOD)
    for k in range(3):
        b = 2 * math.pi * k / 3 + 0.5
        S.capsule(f"stool-leg{k}", (g.x + 0.11 * math.cos(b), g.y + 0.11 * math.sin(b), 0.43), (g.x + 0.17 * math.cos(b), g.y + 0.17 * math.sin(b), 0), 0.018, WOOD)
    C.mac((g.x, g.y, 0.463), 0.52, facing=-32, aim_r=(20, 14, 0), aim_l=(20, 14, 0), mood="curious")
    every = shown + frame
    more = [n for n in lamps if n not in shown] + ["pole", "pole-foot"]
    return {"gap": 40, "every": every, "over": every + more, "bare": every + more,
            "out": {"lampsInTheFrame": 3, "lampsBelowTheFrame": i, "firstHeights": [round(h, 2) for h in t[:12]], "law": "N(t) = n - 1/2", "gapsInMetres": [round(b - a, 3) for a, b in zip(at, at[1:])]}}


if __name__ == "__main__":
    C.SKY = (0.20, 0.27, 0.46)
    hero.run(NAME, build, ((0.0, -5.2, 1.30), (0.0, 0.0, 1.27), 38), (-0.4, -0.7, 0.6))
