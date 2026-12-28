"""Block-out for scene 1 of `ns-space-short-time`: a gentle ribbon beside a large sandglass, a wilder one beside a small sandglass.

    blender-python lean/art/tools/blockout_ns_space_short_time_scene_1.py OUT_DIR

Both ribbons are one smooth formula each. The start is measured by its second derivatives, as on the page. Asserted: the wilder ribbon is
larger in this measure and has the smaller glass; both ribbons lie in the water; two tanks, two glasses.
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

NAME = "ns-space-short-time-scene-1"
TOP, HX, HY, HZ, LEVEL = 0.42, 0.33, 0.17, 0.5, 0.45         # table; a tank: half sides, height, water level
TANKS = {"gentle": -0.66, "wild": 0.7}


def tank(n, x):
    z = TOP + 0.02
    names = []

    def box(k, loc, size, colour, bevel=0.0):
        S.box(f"{n}-{k}", loc, size, colour, bevel=bevel)
        names.append(f"{n}-{k}")

    box("floor", (x, 0, z), (2 * HX, 2 * HY, 0.02), G.WATER_D)
    box("back", (x, HY, z + LEVEL / 2), (2 * HX, 0.01, LEVEL), G.WATER)
    box("dry", (x, HY, z + (LEVEL + HZ) / 2), (2 * HX, 0.01, HZ - LEVEL), G.PALE)
    box("line", (x, HY - 0.008, z + LEVEL), (2 * HX, 0.006, 0.009), G.WATER_L)
    for s in (-1, 1):
        box(f"side{s}", (x + s * HX, 0, z + LEVEL / 2), (0.01, 2 * HY, LEVEL), G.WATER_D)
        for t in (-1, 1):
            box(f"post{s}{t}", (x + s * HX, t * HY, z + HZ / 2), (0.018, 0.018, HZ), G.BRASS, 0.003)
    for h in (0.0, HZ):
        for t in (-1, 1):
            box(f"long{h}{t}", (x, t * HY, z + h), (2 * HX + 0.018, 0.018, 0.018), G.BRASS, 0.003)
            box(f"short{h}{t}", (x + t * HX, 0, z + h), (0.018, 2 * HY, 0.018), G.BRASS, 0.003)
    return names


def ribbon(n, x):
    """Along the tank from left to right; the wild one swings wider and faster, also to the front and the back."""
    if n == "gentle":
        f = lambda s: (0.52 * (s - 0.5), 0.03 * math.sin(2 * math.pi * s), 0.05 * math.sin(2 * math.pi * s + 0.5))
    else:
        w = lambda s: 2 * math.pi * (4.2 * s + 0.8 * s * s)   # a coil of five turns: with two loops it looked like the letters "ll"
        f = lambda s: (0.42 * (s - 0.5) - 0.075 * math.sin(1.0 * w(s) + 0.5), 0.07 * math.cos(w(s)), 0.02 + 0.13 * math.cos(w(s) + 0.3) * (1 - 0.35 * s))
    c = Vector((x, 0, TOP + 0.02 + 0.5 * LEVEL))
    m = 240
    pts = [c + Vector(f(i / m)) for i in range(m + 1)]
    assert all(abs(p.x - x) < HX - 0.03 and abs(p.y) < HY - 0.03 and TOP + 0.06 < p.z < TOP + LEVEL - 0.02 for p in pts), "the ribbon lies in the water"
    bend = [((pts[i + 1] - 2 * pts[i] + pts[i - 1]) * m * m).length_squared for i in range(1, m)]
    C.tube(f"{n}-ribbon", pts[::2], 0.0125, G.AMBER, [0.3 + 0.7 * min(1, i / 10, (m // 2 - i) / 20) for i in range(m // 2 + 1)])
    return f"{n}-ribbon", sum(bend) / m


def glass(n, x, r, h):
    before = set(bpy.data.objects.keys())
    G.TOP, G.GR, G.GH = TOP, r, h
    _, up = G.sandglass(x, -0.12)
    new = []
    for k in [k for k in bpy.data.objects.keys() if k not in before]:
        o = bpy.data.objects[k]
        o.name = f"{n}-{k.split('.')[0]}"
        new.append(o.name)
    return new, math.pi * r * r * h * 2, up


def build():
    C.start(False)
    P.EVENING = G.MORNING
    P.room()
    for o in list(bpy.data.objects):
        if o.name.startswith(("floorpot", "basket")):
            bpy.data.objects.remove(o, do_unlink=True)
    S.bench(TOP, (3.3, 0.95), y=0.02)
    over, size = [], {}
    for n, x in TANKS.items():
        over += tank(n, x)
        name, size[n] = ribbon(n, x)
        over.append(name)
    a, big, _ = glass("gentle", -1.24, 0.13, 0.215)
    b, small, _ = glass("wild", 0.22, 0.058, 0.096)
    over += a + b
    assert size["wild"] > 4 * size["gentle"] and big > 4 * small, "the wilder start has the smaller glass"
    S.box("step", (0.02, 1.2, 0.45), (1.4, 0.46, 0.9), (0.55, 0.38, 0.24), bevel=0.012)
    C.tla((0.02, 1.18, 0.9), 0.8, facing=0, aim_r=(24, 12, 0), aim_l=(24, 12, 0), tail=58)
    Y.tail_out(-1, 1.4)
    C.mac((1.42, -0.05, TOP), 0.47, facing=-34, aim_r=(24, 18, 0), aim_l=(24, 18, 0), mood="curious")
    for o in bpy.data.objects:
        if o.name.startswith(("gentle-", "wild-", "shelf", "pot")):
            o.display.show_shadows = False
    return over, size, big, small


if __name__ == "__main__":
    S.W, S.H = 1200, 750
    os.makedirs(C.OUT, exist_ok=True)
    over, size, big, small = build()
    C.SKY = G.MORNING
    bpy.context.scene.display.light_direction = Vector((0.2, 0.15, 0.96)).normalized()
    C.shot(NAME, (0.02, -3.15, 1.6), (0.02, 0.1, 0.84), 36)
    seen = {k: v["part_seen"] for k, v in exact.layers(C.OUT, NAME, ["gentle-ribbon", "wild-ribbon", "gentle-sand-up", "wild-sand-up"], over, bare=over).items()}
    print({k: round(v, 3) for k, v in size.items()}, "glasses", round(big, 5), round(small, 5), seen)
    assert min(seen["gentle-ribbon"], seen["wild-ribbon"]) > 0.8
    gap = exact.apart(C.OUT, NAME)
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump({"tanks": 2, "sandglasses": 2, "ribbons": 2, "secondDerivativesSquared": {k: round(v, 2) for k, v in size.items()}, "largeGlassOverSmall": round(big / small, 1), "partSeen": seen, "gapToTheFriends_px": gap, "size_px": [S.W, S.H]}, f, indent=1)
    print("ok:blockout", NAME)
