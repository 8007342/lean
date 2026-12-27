"""Block-out for the hero of `fibonacci-nim`: twelve coins in three groups, 8, 3 and 1, and the hand at the single coin.

    blender-python lean/art/tools/blockout_fibonacci_nim.py OUT_DIR [--draft]
        # OUT_DIR/fibonacci-nim.png (1600x1000), -bare.png, -mask.png, -overlay.png (exact.py) and counts.json

The groups are computed: the greedy split of 12 into Fibonacci numbers, no two of them neighbours.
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

NAME, COINS, TOP, R = "fibonacci-nim", 12, 0.50, 0.088
STONE, STONE_D, GOLD, WALNUT, MOSS = (0.80, 0.78, 0.72), (0.62, 0.60, 0.55), (0.85, 0.62, 0.20), (0.42, 0.28, 0.19), (0.47, 0.55, 0.33)


def split(n):
    fib = [1, 2]
    while fib[-1] < n:
        fib.append(fib[-1] + fib[-2])
    out = []
    for f in reversed(fib):
        if f <= n:
            out.append(f)
            n -= f
    assert n == 0 and all(fib.index(a) - fib.index(b) >= 2 for a, b in zip(out, out[1:]))
    return out


def places():
    s = 0.225
    return {8: [(-0.60 + s * (i % 4), -0.02 - s * (i // 4)) for i in range(8)],
            3: [(0.43, -0.30), (0.43 + s, -0.30), (0.43 + s / 2, -0.30 + s * math.sqrt(3) / 2)],
            1: [(0.82, 0.56)]}


def check_numbers():
    G = split(COINS)
    assert G == [8, 3, 1]
    P = places()
    assert all(len(P[g]) == g for g in G) and sum(len(p) for p in P.values()) == COINS
    d = lambda a, b: math.dist(a, b)
    near = max(min(d(a, b) for b in P[g] if b != a) for g in (8, 3) for a in P[g])
    far = min(d(a, b) for g in G for h in G if g != h for a in P[g] for b in P[h])
    assert near > 2.2 * R and far > 1.35 * near, "no two coins touch, and the groups are clearly apart"
    return G, P, round(near, 3), round(far, 3)


def build():
    G, P, near, far = check_numbers()
    C.start(False)
    Y.ground(MOSS)
    Y.wall(3.1, (0.92, 0.86, 0.74), (0.66, 0.50, 0.38), h=2.2)
    S.cyl("table", (0.08, 0, TOP - 0.05), 1.42, 0.1, STONE, verts=128)
    S.cyl("table-foot", (0.08, 0, 0.2), 0.42, 0.42, STONE_D)
    C.tube("trunk", [(-1.55, 1.75, -0.1), (-1.5, 1.8, 0.7), (-1.62, 1.85, 1.5), (-1.5, 1.9, 2.6)], 0.23, WALNUT, [1.35, 1, 0.9, 0.8])
    C.tube("branch", [(-1.6, 1.85, 1.45), (-1.0, 1.75, 1.95), (-0.3, 1.7, 2.15)], 0.09, WALNUT, [1, 0.8, 0.5])
    for i in range(30):                                     # walnut leaves hang into the picture from above
        x = -2.4 + 0.155 * i + 0.05 * math.sin(7 * i)
        z = 2.03 + 0.12 * math.sin(3.1 * i)
        o = S.sphere(f"leaf{i}", (x, 1.6 + 0.12 * math.cos(5 * i), z), (0.15, 0.035, 0.07), C.GREEN if i % 2 else C.GREEN_D)
        o.rotation_euler = (0, math.radians(35 + 25 * math.sin(2 * i)), 0)
    for i, (x, y, r, n) in enumerate(((2.15, 1.7, 0.18, 11),)):
        Y.plants([(x, y, r, n)])
    names = []
    for g in G:
        for i, (x, y) in enumerate(P[g]):
            n = f"coin{g}-{i}"
            Y.lathe(n, (x, y, TOP), [(0.0, 0.0), (R, 0.0), (R, 0.026), (0.83 * R, 0.026), (0.80 * R, 0.019), (0.0, 0.019)], GOLD, 40)
            names.append(n)
    one = Vector((*P[1][0], TOP + 0.026))
    C.tla((1.10, 1.20, 0), 1.26, facing=-30, tail=-70)               # he leans over the edge of the table
    bpy.data.objects["tla-body"].rotation_euler.x += math.radians(18)
    Y.waistcoat((0.47, 0.31, 0.20), (0.60, 0.42, 0.28))
    Y.look_down(-20)
    return G, P, near, far, names, one


def finish(one):
    print("hand left", Y.reach(-1, one + Vector((0.02, 0.09, 0.08))), Y.reach(1, one + Vector((0.72, 0.42, 0.30))))
    h = Y.world("tla-hand1")
    Y.lathe("purse", h + Vector((0.02, -0.05, -0.16)), [(0.0, 0.0), (0.07, 0.01), (0.09, 0.055), (0.075, 0.10), (0.05, 0.125), (0.066, 0.15), (0.0, 0.14)], (0.45, 0.26, 0.17))
    C.torus("purse-cord", h + Vector((0.02, -0.05, -0.035)), 0.052, 0.008, (0.85, 0.66, 0.30))
    C.mac((-0.98, 0.42, TOP), 0.44, facing=26, aim_r=(64, 0, 0), aim_l=(24, 18, 0), mood="puzzled")
    a = Y.world("mac-hand_r")
    b = Vector((-0.86, -0.12, TOP + 0.05))
    S.capsule("rake-stick", a + (a - b) * 0.25, b, 0.012, (0.70, 0.50, 0.30))
    o = S.box("rake", b + Vector((0, -0.01, -0.012)), (0.035, 0.25, 0.07), (0.70, 0.50, 0.30), rot=(0, 0, 12), bevel=0.008)
    return o


if __name__ == "__main__":
    os.makedirs(C.OUT, exist_ok=True)
    G, P, near, far, names, one = build()
    finish(one)
    bpy.context.scene.display.light_direction = Vector((-0.35, -0.6, 0.8)).normalized()
    C.shot(NAME, (0.16, -3.6, 3.35), (0.16, 0.40, 0.52), 41)
    if "--draft" in sys.argv:
        sys.exit(0)
    got = exact.layers(C.OUT, NAME, names, names, names)
    out = {"size_px": [S.W, S.H], "groups": G, "coins": len(names), "gapInAGroup": near, "gapBetweenGroups": far, "coin_px": {n: got[n]["centre_px"] for n in names}, "seen": {n: got[n]["part_seen"] for n in names}}
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump(out, f, indent=1)
    print(out["seen"])
    assert min(out["seen"].values()) > 0.6 and all(v > 0.95 for k, v in out["seen"].items() if not k.startswith("coin1")), "every coin is seen"
    print("ok:blockout", NAME)
