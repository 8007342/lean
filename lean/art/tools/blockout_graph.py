"""Block-out for the new picture of `/graph/`: seven pots in three rows, four, two and one, and vines that only lead downwards.

A pot is a theorem, a vine says that one proof uses another. Asserted: each vine goes from a row to the next lower one, and every pot is joined to the
front pot by exactly one way. Two Mācrons look on. Tlatoāni is not in this picture. (The older layout is `graph` in blockout_classics.py.)

    blender-python lean/art/tools/blockout_graph.py OUT_DIR [--draft]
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
import hero  # noqa: E402
import scene as S  # noqa: E402

NAME, R, PH = "graph", 0.20, 0.27
WOOD, WOOD_D, VINE, LEAF, LEAF_D = (0.62, 0.45, 0.30), (0.48, 0.34, 0.23), (0.30, 0.50, 0.26), (0.46, 0.66, 0.36), (0.38, 0.58, 0.32)
POTS = {0: (0.0, -0.62, 0.0), 1: (-0.72, 0.20, 0.34), 2: (0.72, 0.20, 0.34), 3: (-1.20, 1.10, 0.74), 4: (-0.40, 1.10, 0.74), 5: (0.40, 1.10, 0.74), 6: (1.20, 1.10, 0.74)}
VINES = [(3, 1), (4, 1), (5, 2), (6, 2), (1, 0), (2, 0)]    # from a higher pot to a lower one


def build():
    row = {i: 0 if i == 0 else 1 if i < 3 else 2 for i in POTS}
    assert all(row[a] == row[b] + 1 and POTS[a][2] > POTS[b][2] for a, b in VINES), "vines only lead downwards, from row to row"
    seen, new = {0}, {0}
    while new:
        new = {a for a, b in VINES if b in new} - seen
        seen |= new
    assert seen == set(POTS) and len(VINES) == len(POTS) - 1, "every pot leads to the front pot, by one way"
    C.start(False)
    S.box("floor", (0, 0, -0.05), (40, 30, 0.1), (0.88, 0.83, 0.71), bevel=0)
    S.box("wall", (0, 3.4, 2), (40, 0.1, 6), (0.93, 0.92, 0.84), bevel=0)
    stands = []
    for n, (x, y, z, w) in {"bench-high": (0, 1.10, 0.74, 3.0), "bench-low": (0, 0.20, 0.34, 2.05)}.items():
        stands.append(S.box(n, (x, y, z - 0.035), (w, 0.52, 0.07), WOOD, bevel=0.01).name)
        for s in (-1, 1):
            stands.append(S.box(f"{n}-leg{s}", (x + s * (w / 2 - 0.10), y, (z - 0.07) / 2), (0.09, 0.40, z - 0.07), WOOD_D, bevel=0.006).name)
    parts, soils = [], []
    for i, (x, y, z) in POTS.items():
        before = set(bpy.data.objects.keys())
        S.pot(f"pot{i}", x, y, z, R, PH)
        for k in range(8):
            a = 2 * math.pi * k / 8 + 0.2 * i
            C.tube(f"leaf{i}-{k}", [(x + q * math.cos(a), y + q * math.sin(a), z + PH + dz) for q, dz in ((0, 0), (0.09, 0.17), (0.20, 0.17))], 0.026, LEAF if k % 2 else LEAF_D, [1, 0.85, 0.2])
        parts += [n for n in bpy.data.objects.keys() if n not in before]
        soils.append(f"pot{i}")
    vines = []
    for a, b in VINES:
        p, q = Vector(POTS[a]), Vector(POTS[b])
        d = Vector((q.x - p.x, q.y - p.y, 0)).normalized()
        s, e = p + d * 0.12 + Vector((0, 0, PH)), q - d * 0.12 + Vector((0, 0, PH))
        over, down = p + d * 0.27 + Vector((0, 0, PH + 0.02)), q - d * 0.30 + Vector((0, 0, PH + 0.10))
        C.tube(f"vine{a}{b}", [s, over, (over + down) / 2 + Vector((0, 0, -0.05)), down, e], 0.036, VINE)
        vines.append(f"vine{a}{b}")
    C.mac((-1.52, -0.72, 0), 0.62, facing=40, aim_r=(20, 14, 0), aim_l=(20, 14, 0), mood="happy")
    C.mac((1.52, -0.66, 0), 0.62, facing=-40, aim_r=(20, 14, 0), aim_l=(20, 14, 0), prefix="macb", mood="curious")
    every = soils + vines
    more = [n for n in parts if n not in soils]
    return {"every": every, "over": every + more + stands, "bare": every + more + stands, "least": {n: 0.3 for n in every},
            "out": {"pots": len(POTS), "rows": [4, 2, 1], "vines": VINES, "robots": 2}}


if __name__ == "__main__":
    C.SKY = (0.93, 0.92, 0.84)
    hero.run(NAME, build, ((0.0, -4.3, 2.25), (0.0, 0.18, 0.56), 37, False), (-0.4, -0.5, 0.8))
    path = os.path.join(C.OUT, "counts.json")
    with open(path) as f:
        got = json.load(f)
    got["gapToTheFriends_px"] = exact.apart(C.OUT, NAME, ("mac", "macb"))
    with open(path, "w") as f:
        json.dump(got, f, indent=1)
