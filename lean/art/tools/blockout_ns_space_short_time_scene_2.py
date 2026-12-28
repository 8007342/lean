"""Block-out for scene 2 of `ns-space-short-time`: the sand has run out, and a cloth hangs over the tank.

    blender-python lean/art/tools/blockout_ns_space_short_time_scene_2.py OUT_DIR

The cloth does not say what is under it. Asserted: it hides the whole tank, down to the table; no sand is left in the upper bulb.
"""
import json
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bpy  # noqa: E402
from mathutils import Vector  # noqa: E402
import blockout_classics as C  # noqa: E402
import blockout_ns_plane_global as P  # noqa: E402  (the same workshop)
import blockout_ns_space_short_time as G  # noqa: E402  (its sandglass and colours)
import courtyard as Y  # noqa: E402
import exact  # noqa: E402
import scene as S  # noqa: E402

NAME = "ns-space-short-time-scene-2"
TOP, X, HX, HY, HZ = 0.42, 0.28, 0.5, 0.26, 0.6              # table; place, half sides and height of the hidden tank
CLOTH, CLOTH_D = (0.93, 0.88, 0.78), (0.8, 0.73, 0.62)


def cloth():
    """A plain cloth over a box: flat on top, soft folds down to the table. The tank under it is not even built."""
    n, rows = 240, 14
    ring = []                                                # once round a rounded box, with the direction outwards
    for sx, sy, b in ((1, -1, -90), (1, 1, 0), (-1, 1, 90), (-1, -1, 180)):
        ring += [(X + sx * (HX - 0.03) + 0.05 * math.cos(math.radians(b + 10 * i)), sy * (HY - 0.03) + 0.05 * math.sin(math.radians(b + 10 * i)), math.radians(b + 10 * i)) for i in range(10)]
    dense = []
    for i in range(len(ring)):
        p, q = ring[i], ring[(i + 1) % len(ring)]
        k = max(1, round(math.hypot(q[0] - p[0], q[1] - p[1]) / 0.012))
        da = (q[2] - p[2] + math.pi) % (2 * math.pi) - math.pi
        dense += [(p[0] + (q[0] - p[0]) * j / k, p[1] + (q[1] - p[1]) * j / k, p[2] + da * j / k) for j in range(k)]
    n = len(dense)
    vs = []
    for r in range(rows + 1):
        t = r / rows
        for i, (x, y, a) in enumerate(dense):
            fold = 0.034 * t ** 1.2 * (1 + math.sin(2 * math.pi * 17 * i / n)) + 0.02 * t
            vs.append((x + fold * math.cos(a), y + fold * math.sin(a), TOP + 0.004 + (HZ + 0.02) * (1 - t)))
    me = bpy.data.meshes.new("cloth")
    me.from_pydata(vs, [], [(r * n + i, r * n + (i + 1) % n, (r + 1) * n + (i + 1) % n, (r + 1) * n + i) for r in range(rows) for i in range(n)] + [tuple(range(n - 1, -1, -1))])
    me.materials.append(S.mat(CLOTH))
    for p in me.polygons:
        p.use_smooth = len(p.vertices) == 4
    o = bpy.data.objects.new("cloth", me)
    bpy.context.scene.collection.objects.link(o)
    names = ["cloth"]
    for i in range(n):                                       # a darker line in the bottom of each fold
        if math.sin(2 * math.pi * 17 * i / n) < math.sin(2 * math.pi * 17 * ((i + 1) % n) / n) and math.sin(2 * math.pi * 17 * i / n) <= math.sin(2 * math.pi * 17 * ((i - 1) % n) / n) and dense[i][1] < -HY + 0.05:
            C.tube(f"fold{i}", [Vector(vs[r * n + i]) + Vector((0, -0.002, 0)) for r in range(3, rows + 1)], 0.0045, CLOTH_D, [0.3 + 0.7 * (r - 3) / (rows - 3) for r in range(3, rows + 1)])
            names.append(f"fold{i}")
    assert min(v[2] for v in vs) < TOP + 0.01 and min(v[0] for v in vs) <= X - HX and max(v[0] for v in vs) >= X + HX and max(v[2] for v in vs) > TOP + HZ, "the tank is fully covered"
    return names


def run_out(x, y):
    """The sandglass with all sand below."""
    G.TOP, G.GR, G.GH = TOP, 0.1, 0.165
    z0 = TOP + 0.02
    mid, d = z0 + G.GH, G.GH / 200
    vol = lambda a, b: sum(math.pi * max(G.bulb((i + 0.5) * d) - 0.006, 0.002) ** 2 * d for i in range(200) if a <= (i + 0.5) * d < b)
    part = G.FILL * vol(0, G.GH)
    low = next(i * d for i in range(201) if vol(G.GH - i * d, G.GH) >= part)
    parts = [G.lathe("glass-wall", [(G.bulb(abs(h)) + 0.002, mid + h) for h in [G.GH * (i / 40 - 1) for i in range(81)]], G.PALE, half=True),
             G.lathe("sand-down", [(max(G.bulb(h) - 0.006, 0.003), mid - h) for h in [G.GH - low * i / 24 for i in range(25)]], G.SAND)]
    for o in parts:
        o.location = (x, y, 0)
    assert mid - G.GH + low < mid, "all sand is under the neck"
    names = [o.name for o in parts]
    for k, z in enumerate((z0 - 0.01, mid + G.GH + 0.01)):
        S.cyl(f"glass-plate{k}", (x, y, z), G.GR + 0.035, 0.022, G.OAK)
        names.append(f"glass-plate{k}")
    for k in range(3):
        a = math.radians((0, 90, 180)[k])
        S.cyl(f"glass-post{k}", (x + (G.GR + 0.02) * math.cos(a), y + (G.GR + 0.02) * math.sin(a), mid), 0.009, 2 * G.GH, G.OAK_D)
        names.append(f"glass-post{k}")
    return names


def build():
    C.start(False)
    P.EVENING = G.MORNING
    P.room()
    for o in list(bpy.data.objects):
        if o.name.startswith(("floorpot", "basket")):
            bpy.data.objects.remove(o, do_unlink=True)
    S.bench(TOP, (3.0, 0.95), y=0.02)
    over = cloth() + run_out(-0.5, -0.2)
    S.box("step", (-1.55, 1.0, 0.21), (1.2, 0.46, 0.42), (0.27, 0.18, 0.12), bevel=0.012)
    C.tla((-1.4, 0.98, 0.42), 0.94, facing=26, aim_r=(14, 8, 0), aim_l=(14, 8, 0), tail=-54, head_turn=8)
    Y.tail_out(-1, 1.4)
    C.mac((1.24, -0.05, TOP), 0.54, facing=-52, aim_r=(16, 12, 0), aim_l=(16, 12, 0), mood="curious")
    for o in bpy.data.objects:
        if o.name.startswith(("glass", "sand", "fold", "cloth", "shelf", "pot")):
            o.display.show_shadows = False
    return over


if __name__ == "__main__":
    S.W, S.H = 1200, 750
    os.makedirs(C.OUT, exist_ok=True)
    over = build()
    C.SKY = G.MORNING
    bpy.context.scene.display.light_direction = Vector((0.2, 0.15, 0.96)).normalized()
    C.shot(NAME, (-0.08, -3.05, 1.55), (-0.08, 0.1, 0.82), 35)
    seen = {k: v["part_seen"] for k, v in exact.layers(C.OUT, NAME, ["cloth", "sand-down"], over, bare=over).items()}
    print(seen)
    gap = exact.apart(C.OUT, NAME)
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump({"cloths": 1, "sandglasses": 1, "sandInTheUpperBulb": 0, "tank": "fully covered", "partSeen": seen, "gapToTheFriends_px": gap, "size_px": [S.W, S.H]}, f, indent=1)
    print("ok:blockout", NAME)
