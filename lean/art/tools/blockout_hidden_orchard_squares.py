"""Block-out for the hero of `hidden-orchard-squares`: a true orchard of 15 by 21 trees, with the first hidden square of four trees.

    blender-python lean/art/tools/blockout_hidden_orchard_squares.py OUT_DIR [--draft]
        # OUT_DIR/hidden-orchard-squares.png (1600x1000), -bare.png, -mask.png, -overlay.png (exact.py) and counts.json

Tlatoāni stands at the corner (0, 0). The trees stand on the points (x, y) with x = 1 to 15 and y = 1 to 21. A tree is hidden if x and y have a
common divisor above 1. The program looks for the squares of 2 by 2 hidden trees: there is only one, at (14, 20). The picture is to scale.
The cord goes from the corner to the tagged tree (15, 20). It meets the trees (3, 4), (6, 8), (9, 12) and (12, 16) before.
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
import figures as F  # noqa: E402
import scene as S  # noqa: E402

NAME, NX, NY, U, OX, OY = "hidden-orchard-squares", 15, 21, 0.25, -1.95, -1.55
BARK, BARK_D, MOSS, GOLD, CORD = (0.40, 0.28, 0.20), (0.28, 0.19, 0.14), (0.66, 0.70, 0.46), (1.0, 0.80, 0.28), (0.97, 0.95, 0.88)
AIM = (15, 20)


def check_numbers():
    hidden = lambda x, y: math.gcd(x, y) > 1
    sq = [(a, b) for a in range(1, NX) for b in range(1, NY) if all(hidden(a + i, b + j) for i in (0, 1) for j in (0, 1))]
    assert sq == [(14, 20)], sq
    tagged = [(14 + i, 20 + j) for i in (0, 1) for j in (0, 1)]
    g = math.gcd(*AIM)
    way = [(AIM[0] // g * k, AIM[1] // g * k) for k in range(1, g)]
    assert AIM in tagged and way == [(3, 4), (6, 8), (9, 12), (12, 16)]
    seen = sum(not hidden(x, y) for x in range(1, NX + 1) for y in range(1, NY + 1))
    assert seen > NX * NY / 2, "most trees can be seen"
    return tagged, way, seen


def at(x, y, z=0.0):
    return Vector((OX + x * U, OY + y * U, z))


def tree(name, p, h, color):
    """A young bare tree as one object: a thin trunk and six twigs."""
    v, f = [], []

    def stick(a, b, r0, r1):
        d = (b - a).normalized()
        s = d.cross(Vector((0.3, 1, 0.2))).normalized()
        t, k = d.cross(s), len(v)
        for q, r in ((a, r0), (b, r1)):
            v.extend(q + r * (math.cos(2 * math.pi * i / 6) * s + math.sin(2 * math.pi * i / 6) * t) for i in range(6))
        f.extend((k + i, k + (i + 1) % 6, k + 6 + (i + 1) % 6, k + 6 + i) for i in range(6))
        f.append(tuple(range(k + 6, k + 12)))
    stick(p, p + Vector((0, 0, h)), 0.0085, 0.005)
    turn = 2.4 * (sum(map(ord, name)) % 7)
    for i in range(6):
        a, z = turn + 2.4 * i, h * (0.55 + 0.07 * i)
        stick(p + Vector((0, 0, z)), p + Vector((0.062 * math.cos(a), 0.062 * math.sin(a), z + 0.075)), 0.004, 0.002)
    me = bpy.data.meshes.new(name)
    me.from_pydata(v, [], f)
    o = bpy.data.objects.new(name, me)
    bpy.context.scene.collection.objects.link(o)
    return S._finish(o, name, color)


def build():
    tagged, way, seen = check_numbers()
    C.start(False)
    Y.ground(MOSS)
    trees = []
    for x in range(1, NX + 1):
        for y in range(1, NY + 1):
            tree(f"tree{x},{y}", at(x, y), 0.36, BARK_D if (x, y) in way else BARK)
            trees.append(f"tree{x},{y}")
    tags = []
    for x, y in tagged:
        o = S.box(f"tag{x},{y}", at(x, y, 0.205) + Vector((0, -0.016, 0)), (0.075, 0.012, 0.10), GOLD, bevel=0.012)
        tags.append(o.name)
    z = 0.17
    S.capsule("cord", at(0, 0, z), at(*AIM, z), 0.0065, CORD)
    S.box("lawn-wall", (0, 5.6, 0.2), (16, 0.2, 0.4), (0.92, 0.86, 0.74), bevel=0.02)
    # he stands behind the corner, with the start of the cord in his hand, and turns to us
    p = at(0, 0)
    C.tla((p.x - 0.28, p.y + 0.04, 0), 0.92, facing=16, tail=66)
    body = bpy.data.objects["tla-body"]
    F.ring("scarf", body, (0, -0.02, 0.715), 0.135, 0.045, (0.36, 0.46, 0.24), rot=(10, 0, 0))
    F.rod("scarf-end", body, (0.07, -0.15, 0.70), (0.10, -0.25, 0.44), 0.042, 0.05, (0.36, 0.46, 0.24))
    Y.look_down(-8)
    print("hands left", Y.reach(1, at(0, 0, z + 0.02)))
    q = at(15.9, 20.2)
    C.mac((q.x + 0.05, q.y, 0), 0.50, facing=-24, aim_r=(84, 16, 0), aim_l=(20, 16, 0), mood="happy")
    return tagged, way, seen, trees, tags


if __name__ == "__main__":
    os.makedirs(C.OUT, exist_ok=True)
    tagged, way, seen, trees, tags = build()
    bpy.context.scene.display.light_direction = Vector((-0.55, -0.35, 0.75)).normalized()
    C.shot(NAME, (-0.48, -4.75, 4.7), (-0.48, 0.74, 0.0), 38)
    if "--draft" in sys.argv:
        sys.exit(0)
    main = [f"tree{x},{y}" for x, y in tagged + way]
    every = tags + ["cord"] + main
    got = exact.layers(C.OUT, NAME, every, trees + tags + ["cord"], trees + tags + ["cord"])
    out = {"size_px": [S.W, S.H], "columns": NX, "rows": NY, "trees": len(trees), "treesSeenFromTheCorner": seen, "tagged": tagged, "commonDivisors": [math.gcd(*t) for t in tagged], "cordTo": AIM, "treesInItsWay": way,
           "things": {n: got[n] for n in every}}
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump(out, f, indent=1)
    print({n: (got[n]["pixels"], got[n]["part_seen"]) for n in every})
    assert all(got[t]["part_seen"] > 0.75 and got[t]["pixels"] > 60 for t in tags) and got["cord"]["part_seen"] > 0.7
    print("ok:blockout", NAME)
