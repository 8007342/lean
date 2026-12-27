"""Block-out for the hero of `anning-erdos`: a long row of pegs at whole distances, a chain of six links, and a triangle with sides 3, 4 and 5.

    blender-python lean/art/tools/blockout_anning_erdos.py OUT_DIR [--draft]
        # OUT_DIR/anning-erdos.png (1600x1000), -bare.png, -mask.png, -overlay.png (exact.py) and counts.json

One unit is one link of the chain. The pegs of the row stand at whole numbers of units, at different gaps, and the row leaves the picture on
both sides. The triangle has the same unit.
"""
import json
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import bpy  # noqa: E402
from bpy_extras.object_utils import world_to_camera_view  # noqa: E402
from mathutils import Vector  # noqa: E402
import blockout_classics as C  # noqa: E402
import courtyard as Y  # noqa: E402
import exact  # noqa: E402
import scene as S  # noqa: E402

NAME, U, X0, ROW, ZC = "anning-erdos", 0.17, 0.0, 0.30, 0.20
PEGS = [-22, -17, -15, -11, -8, -3, 3, 5, 9, 12, 14, 19, 22]
CHAIN = (-3, 3)
TRI = [(-2, -7), (2, -7), (-2, -4)]
GRAVEL, WOOD, INDIGO, STEEL = (0.70, 0.69, 0.68), (0.66, 0.46, 0.28), (0.24, 0.26, 0.52), (0.36, 0.40, 0.48)


def check_numbers():
    gaps = [b - a for a, b in zip(PEGS, PEGS[1:])]
    assert all(isinstance(p, int) for p in PEGS) and min(gaps) > 0 and len(set(gaps)) >= 4, "whole distances, different gaps"
    assert all(c in PEGS for c in CHAIN) and gaps[PEGS.index(CHAIN[0])] == CHAIN[1] - CHAIN[0] == 6
    d = sorted(math.dist(a, b) for i, a in enumerate(TRI) for b in TRI[:i])
    assert d == [3, 4, 5], d
    return gaps


def link(name, x, flat):
    """One long link, from x to x + U, as one object: a closed tube round a long oval."""
    n, m, r, a, b = 28, 8, 0.0095, U / 2, 0.034
    v, f = [], []
    for i in range(n):
        t = 2 * math.pi * i / n
        c, s = math.cos(t), math.sin(t)
        p = Vector(((a - b) * (1 if c > 0 else -1) * min(1, abs(c) * 3) + b * c, b * s, 0))
        nrm = Vector((c, s, 0))
        for j in range(m):
            q = 2 * math.pi * j / m
            w = p + r * (math.cos(q) * nrm + math.sin(q) * Vector((0, 0, 1)))
            w = w if flat else Vector((w.x, w.z, w.y))
            v.append(Vector((x + U / 2, ROW, ZC)) + w)
    for i in range(n):
        for j in range(m):
            f.append((i * m + j, i * m + (j + 1) % m, ((i + 1) % n) * m + (j + 1) % m, ((i + 1) % n) * m + j))
    return Y.mesh(name, v, f, STEEL)


def peg(name, x, y, h=0.30):
    return Y.lathe(name, (x, y, 0), [(0.0, 0.0), (0.026, 0.0), (0.024, h - 0.03), (0.036, h - 0.02), (0.036, h), (0.024, h + 0.008), (0.0, h + 0.01)], WOOD, 20)


def build():
    gaps = check_numbers()
    C.start(False)
    Y.ground((0.60, 0.66, 0.46))
    S.box("gravel", (0, 0.0, 0.0), (14, 3.0, 0.02), GRAVEL, bevel=0.004)
    S.box("base", (0, 2.45, 0.25), (14, 0.2, 0.5), (0.88, 0.80, 0.68), bevel=0.01)      # the greenhouse: a low wall, posts and glass
    S.box("glass", (0, 2.5, 1.5), (14, 0.04, 2.0), (0.80, 0.90, 0.90), bevel=0)
    for i in range(-5, 6):
        S.box(f"glass-post{i}", (0.95 * i, 2.44, 1.4), (0.07, 0.08, 1.9), (0.94, 0.94, 0.90), bevel=0.006)
        x = 0.95 * i + 0.45                                 # young vines at the wall
        C.tube(f"vine{i}", [(x, 2.25, 0), (x + 0.06, 2.3, 0.4), (x - 0.05, 2.32, 0.8), (x + 0.05, 2.33, 1.15)], 0.016, (0.45, 0.36, 0.22))
        for j in range(6):
            s = 1 if j % 2 else -1
            S.sphere(f"vl{i}{j}", (x + s * 0.10, 2.24, 0.25 + 0.16 * j), (0.085, 0.02, 0.06), C.GREEN if j % 2 else C.GREEN_D)
    pegs = []
    for p in PEGS:
        peg(f"peg{p}", X0 + p * U, ROW)
        pegs.append(f"peg{p}")
    links = [link(f"link{i}", X0 + (CHAIN[0] + i) * U, i % 2 == 0).name for i in range(6)]
    tri = []
    for i, (x, y) in enumerate(TRI):
        peg(f"tri{i}", X0 + x * U, ROW + y * U, 0.24)
        tri.append(f"tri{i}")
    for i in range(3):                                      # a thin string round the three pegs
        (p, q), (r, s) = TRI[i], TRI[(i + 1) % 3]
        S.capsule(f"string{i}", (X0 + p * U, ROW + q * U, 0.165), (X0 + r * U, ROW + s * U, 0.165), 0.0085, (0.76, 0.25, 0.20))
        tri.append(f"string{i}")
    b = X0 + CHAIN[1] * U
    C.tla((b + 0.26, ROW + 0.55, 0), 1.2, facing=-16, tail=-66)
    Y.dress(INDIGO)
    Y.look_down(-6)
    print("hands left", Y.reach(-1, (b + 0.02, ROW + 0.08, ZC + 0.16)))
    a = X0 + CHAIN[0] * U
    C.mac((a - 0.30, ROW + 0.36, 0.01), 0.54, facing=24, aim_r=(96, 74, 0), aim_l=(62, 0, 0), mood="happy")
    h = Y.world("mac-hand_r")
    top = h + Vector((-0.17, -0.02, 0.10))
    S.capsule("mallet-stick", h + Vector((0.04, 0, -0.03)), top, 0.012, (0.80, 0.62, 0.40))
    o = S.cyl("mallet", top, 0.045, 0.14, (0.60, 0.40, 0.24), verts=32)
    o.rotation_euler = (0, math.radians(30), math.radians(10))
    return gaps, pegs, links, tri


if __name__ == "__main__":
    os.makedirs(C.OUT, exist_ok=True)
    gaps, pegs, links, tri = build()
    bpy.context.scene.display.light_direction = Vector((-0.55, -0.3, 0.8)).normalized()
    C.shot(NAME, (0.0, -3.6, 3.15), (0.0, 0.22, 0.30), 41)
    if "--draft" in sys.argv:
        sys.exit(0)
    cam = bpy.context.scene.camera
    inside = [p for p in PEGS if 0.0 < world_to_camera_view(bpy.context.scene, cam, Vector((X0 + p * U, ROW, 0.15))).x < 1.0]
    assert PEGS[0] not in inside and PEGS[-1] not in inside, "the row runs out of the picture on both sides"
    every = pegs + links + tri
    got = exact.layers(C.OUT, NAME, every, every, every)
    out = {"size_px": [S.W, S.H], "row": PEGS, "gaps": gaps, "inThePicture": inside, "chain": {"from": CHAIN[0], "to": CHAIN[1], "links": len(links)}, "triangle": {"points": TRI, "sides": [3, 4, 5]},
           "peg_px": {str(p): got[f"peg{p}"]["centre_px"] for p in inside}, "seen": {n: got[n]["part_seen"] for n in [f"peg{p}" for p in inside] + links + tri}}
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump(out, f, indent=1)
    print(inside, out["seen"])
    assert min(out["seen"].values()) > 0.5
    print("ok:blockout", NAME)
