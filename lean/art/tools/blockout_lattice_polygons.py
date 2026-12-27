"""Block-out for the hero of `lattice-polygons`: a tilted square with its corners on the crossings of a net, and an octagon that is held up.

    blender-python lean/art/tools/blockout_lattice_polygons.py OUT_DIR [--draft]
        # OUT_DIR/lattice-polygons.png (1600x1000), -bare.png, -mask.png, -overlay.png (exact.py) and counts.json

From one corner of the square to the next it is three gaps one way and one gap the other way. A crossing is (column, row) from 0, from the near left.
"""
import json
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import bpy  # noqa: E402
from mathutils import Vector  # noqa: E402
import blockout_classics as C  # noqa: E402
import courtyard as Y  # noqa: E402
import exact  # noqa: E402
import scene as S  # noqa: E402

NAME, NC, NR, U, CX, CY, Z = "lattice-polygons", 13, 8, 0.235, 0.0, -0.38, 0.14
STONE, CORD, BRICK, WEIGHT, WOOD, STRAW = (0.66, 0.62, 0.57), (0.98, 0.97, 0.92), (0.76, 0.24, 0.17), (0.28, 0.26, 0.30), (0.52, 0.36, 0.22), (0.92, 0.78, 0.46)
FIRST = (4, 1)


def check_numbers():
    P, d = [FIRST], (3, 1)
    for _ in range(3):
        P.append((P[-1][0] + d[0], P[-1][1] + d[1]))
        d = (-d[1], d[0])
    assert (P[-1][0] + d[0], P[-1][1] + d[1]) == P[0], "the four sides close"
    side = [(b[0] - a[0], b[1] - a[1]) for a, b in zip(P, P[1:] + P[:1])]
    assert all(sorted(map(abs, s)) == [1, 3] for s in side) and all(a[0] * b[0] + a[1] * b[1] == 0 for a, b in zip(side, side[1:])), "equal sides, right angles"
    assert all(0 < c < NC - 1 and 0 < r < NR - 1 for c, r in P), "all corners on crossings"
    return P


def at(c, r, z=Z):
    return Vector((CX + (c - (NC - 1) / 2) * U, CY + (r - (NR - 1) / 2) * U, z))


def build(cam):
    P = check_numbers()
    C.start(False)
    Y.ground((0.74, 0.68, 0.60))
    for i in range(-5, 6):                                  # large paving stones, in rows that do not follow the net
        for j in range(-3, 6):
            S.box(f"pave{i},{j}", (0.71 * i + 0.17 * (j % 2), 0.53 * j + 0.1, 0.004), (0.69, 0.51, 0.02), STONE if (i + j) % 3 else (0.71, 0.67, 0.61), bevel=0.006)
    Y.wall(3.0, (0.95, 0.89, 0.76), (0.72, 0.46, 0.34))
    Y.plants([(-2.25, 1.6, 0.18, 11), (2.25, 1.75, 0.18, 11)])
    cords, o = [], 0.07
    for c in range(NC):
        S.capsule(f"cordc{c}", at(c, -0.3), at(c, NR - 0.7), 0.008, CORD)
        cords.append(f"cordc{c}")
    for r in range(NR):
        S.capsule(f"cordr{r}", at(-0.3, r), at(NC - 0.7, r), 0.008, CORD)
        cords.append(f"cordr{r}")
    a, b = at(-0.3, -0.3), at(NC - 0.7, NR - 0.7)           # the wooden frame that holds the net
    for n, (p, q) in enumerate((((a.x, a.y), (b.x, a.y)), ((b.x, a.y), (b.x, b.y)), ((b.x, b.y), (a.x, b.y)), ((a.x, b.y), (a.x, a.y)))):
        S.capsule(f"net-frame{n}", (*p, Z), (*q, Z), 0.022, WOOD)
    for n, (x, y) in enumerate(((a.x, a.y), (b.x, a.y), (a.x, b.y), (b.x, b.y))):
        S.capsule(f"net-leg{n}", (x, y, 0), (x, y, Z + 0.02), 0.028, WOOD)
    rods, weights = [], []
    for i in range(4):
        S.capsule(f"rod{i}", at(*P[i], Z + 0.026), at(*P[(i + 1) % 4], Z + 0.026), 0.019, BRICK)
        rods.append(f"rod{i}")
        Y.lathe(f"weight{i}", at(*P[i], Z + 0.02), [(0.0, 0.0), (0.052, 0.0), (0.056, 0.012), (0.05, 0.034), (0.02, 0.04), (0.017, 0.055), (0.0, 0.06)], WEIGHT)
        weights.append(f"weight{i}")
    C.tla((0.42, b.y + 0.66, 0), 1.16, facing=0, tail=-66)
    Y.look_down(-6)
    head = bpy.data.objects["tla-head"]
    import figures as F
    brim = S.cyl("hat-brim", (0, 0, 0), 0.50, 0.025, STRAW, verts=64)
    crown = S.sphere("hat-crown", (0, 0, 0), (0.27, 0.25, 0.17), STRAW)
    band = S.cyl("hat-band", (0, 0, 0), 0.268, 0.05, BRICK, verts=64)
    for o_, dz, sy in ((brim, 0.235, 0.86), (crown, 0.25, 1), (band, 0.265, 0.93)):
        o_.parent = head
        o_.location, o_.scale.y = (0, 0.06, dz), o_.scale.y * sy
        o_.rotation_euler = (math.radians(14), 0, 0)
    h = Y.world("tla-head")
    to = (Vector(cam) - h).normalized()                     # the octagon stands between his face and us, square to our view
    mid = h + to * 0.62 + Vector((0, 0, -0.03))
    u = Vector((1, 0, 0))
    w = to.cross(u).normalized()
    R = 0.48
    corner = [mid + R * (math.cos(math.pi * (2 * k + 1) / 8) * u + math.sin(math.pi * (2 * k + 1) / 8) * w) for k in range(8)]
    side = [(q - p).length for p, q in zip(corner, corner[1:] + corner[:1])]
    assert max(side) - min(side) < 1e-6 and min(p.z for p in corner) > Z + 0.2, "a regular octagon, high above the net"
    octa = []
    for k in range(8):
        S.capsule(f"octa{k}", corner[k], corner[(k + 1) % 8], 0.021, (0.24, 0.42, 0.55))
        octa.append(f"octa{k}")
    low = min(corner, key=lambda p: (round(p.z, 3), p.x))
    C.mac((mid.x - 0.80, b.y + 0.26, 0), 0.56, facing=8, aim_r=(20, 18, 0), aim_l=(100, 40, 0), mood="puzzled")
    hand = Y.world("mac-hand_l")
    S.capsule("handle", hand + (hand - low).normalized() * 0.09, low, 0.016, WOOD)          # the octagon is on a long handle
    print("octagon", [round(v, 2) for v in mid], "low", [round(v, 2) for v in low])
    print("hands left", Y.reach(1, mid + R * 1.0 * u + Vector((0.02, 0.05, -0.12))))
    x, y = 1.72, b.y + 0.50                                 # a few loose rods, as long as the four
    L = U * math.sqrt(10)
    for i in range(3):
        S.capsule(f"loose{i}", (x - L / 2, y + 0.07 * i, 0.035), (x + L / 2, y + 0.07 * i + 0.05, 0.035), 0.019, BRICK)
    return P, cords, rods, weights, octa


if __name__ == "__main__":
    os.makedirs(C.OUT, exist_ok=True)
    CAM = (0.05, -3.9, 3.85)
    P, cords, rods, weights, octa = build(CAM)
    bpy.context.scene.display.light_direction = Vector((-0.2, -0.3, 0.95)).normalized()
    C.shot(NAME, CAM, (0.05, 0.36, 0.38), 40)
    if "--draft" in sys.argv:
        sys.exit(0)
    every = rods + weights + octa + cords
    a, b = at(-0.3, -0.3), at(NC - 0.7, NR - 0.7)
    got = exact.layers(C.OUT, NAME, every, every, every,
                       [([f"net-frame{n}" for n in range(4)] + [f"net-leg{n}" for n in range(4)], (a.x, b.x, a.y, b.y))])
    out = {"size_px": [S.W, S.H], "cords": [NC, NR], "corners": P, "corner_px": [got[w]["centre_px"] for w in weights], "sidesOfTheFrame": len(octa), "seen": {n: got[n]["part_seen"] for n in every}}
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump(out, f, indent=1)
    print(out["seen"])
    assert all(got[n]["part_seen"] > 0.7 for n in rods + weights + octa) and all(got[n]["part_seen"] > 0.45 for n in cords)
    print("ok:blockout", NAME)
