"""Block-out for scene-1 of `zeta-zeros-near-height`: Jensen's bound, with the two discs of the page.

The centre is 2 + iT, the radii are 15/8 and 7/4, and the pole is the line with real part 1/2, all to one scale. So the hoops stand mostly on the right of the
pole. The lamps are evenly spaced: their distance is the mean distance of zeros at the height T = 1000000. They are not single zeros.

    blender-python lean/art/tools/blockout_zeta_zeros_near_height_scene_1.py OUT_DIR [--draft]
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

NAME, U, T = "zeta-zeros-near-height-scene-1", 0.42, 1e6
CX, CZ = 0.18, 1.26
YELLOW, TEAL, LIGHT, IRON = (1.0, 0.85, 0.36), (0.30, 0.66, 0.66), (0.62, 0.84, 0.82), (0.24, 0.24, 0.34)


def build():
    big, small, off = 15 / 8, 7 / 4, 2 - 1 / 2
    d = 2 * math.pi / math.log(T / (2 * math.pi))
    t = [d * (k + 0.5) for k in range(-12, 12)]
    dist = [math.hypot(off, y) for y in t]
    counted = [i for i, q in enumerate(dist) if q < small]
    assert len(counted) == 4 and all(q < small - 0.03 or q > big + 0.03 for q in dist), "no lamp lies between the hoops or on one"
    assert math.hypot(off, 0.5) < small, "as on the page: the small disc holds the window of height 1"
    C.start(False)
    S.box("lawn", (0, 12, -0.1), (50, 30, 0.2), (0.20, 0.28, 0.32), bevel=0)
    for i in range(-6, 7):
        S.sphere(f"hedge{i}", (1.0 * i, 5.2 + 0.3 * (i % 2), 0.2), (0.85, 0.4, 0.55), (0.15, 0.25, 0.29) if i % 2 else (0.17, 0.28, 0.31))
    px = CX - off * U
    S.capsule("pole", (px, 0.03, 0), (px, 0.03, 6), 0.030, IRON)
    S.cyl("pole-foot", (px, 0.03, 0.04), 0.13, 0.08, IRON)
    lamps = []
    for i, y in enumerate(t):
        z = CZ + U * y
        if 0.16 < z < 4.5:
            S.sphere(f"lamp{i}", (px, -0.02, z), (0.058,) * 3, YELLOW)
            lamps.append(f"lamp{i}")
    inside = [f"lamp{i}" for i in counted]
    c = Vector((CX, -0.06, CZ))
    hoops = [C.torus("hoop-large", c, big * U, 0.017, TEAL, rot=(90, 0, 0)).name, C.torus("hoop-small", c, small * U, 0.014, LIGHT, rot=(90, 0, 0)).name]
    for k, a in enumerate((25, 155, 270)):                  # three short pegs hold the small hoop in the large one
        u = Vector((math.cos(math.radians(a)), 0, math.sin(math.radians(a))))
        S.capsule(f"peg{k}", c + small * U * u, c + big * U * u, 0.009, TEAL)
    S.capsule("wire", c + Vector((-small * U, 0.02, 0)), c + Vector((small * U, 0.02, 0)), 0.004, LIGHT)    # a thin wire carries a glass bead in the middle
    for n, p in (("bead-middle", c), ("bead-edge", c + Vector((big * U, 0, 0)))):
        S.sphere(n, p + Vector((0, -0.01, 0)), (0.042,) * 3, (0.86, 0.94, 0.95))
    foot = CZ - big * U
    S.capsule("stand", (CX, -0.05, 0), (CX, -0.05, foot), 0.018, IRON)                       # a rod carries the weight, Mācron holds them upright
    a = math.radians(-48)
    g = Vector((CX + big * U * math.cos(a), -0.08, CZ + big * U * math.sin(a)))
    S.cyl("stool", (g.x + 0.20, -0.06, 0.31), 0.16, 0.04, (0.46, 0.32, 0.22))
    for k in range(3):
        b = 2 * math.pi * k / 3 + 0.5
        S.capsule(f"stool-leg{k}", (g.x + 0.20 + 0.09 * math.cos(b), -0.06 + 0.09 * math.sin(b), 0.30), (g.x + 0.20 + 0.14 * math.cos(b), -0.06 + 0.14 * math.sin(b), 0), 0.016, (0.40, 0.27, 0.18))
    C.mac((g.x + 0.20, -0.06, 0.33), 0.46, facing=-20, aim_l=(20, 14, 0), mood="happy")
    print("mac hand", Y.reach(-1, g, "mac"))
    C.tla((1.68, 0.10, 0), 1.18, facing=-24, tail=70)
    Y.dress((0.86, 0.84, 0.78))
    bpy.data.objects["tla-arm_r"].rotation_euler = [math.radians(v) for v in (-24, 64, 0)]        # he points at the bead on the edge
    every = hoops + inside
    more = [n for n in lamps if n not in inside]
    return {"held": [(-1, "mac")], "every": every, "over": every + more + ["pole", "bead-middle", "bead-edge", "wire", "peg0", "peg1", "peg2"], "bare": every + more + ["bead-middle", "bead-edge", "wire", "peg0", "peg1", "peg2"], "least": {n: 0.5 for n in every},
            "out": {"hoops": 2, "radii": [big, small], "distanceOfThePoleFromTheCentre": off, "lampsInTheSmallHoop": len(inside), "lampsBetweenTheHoops": 0, "distanceOfTheLamps": round(d, 4), "atTheHeight": T}}


if __name__ == "__main__":
    C.SKY = (0.20, 0.27, 0.46)
    hero.run(NAME, build, ((0.52, -4.9, 1.45), (0.52, 0.0, 1.12), 40), (-0.4, -0.7, 0.6), size=hero.SCENE)
