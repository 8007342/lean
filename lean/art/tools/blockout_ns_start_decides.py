"""Block-out for the hero of `ns-start-decides`: two glass maps on top of each other, whose curves nearly agree.

    blender-python lean/art/tools/blockout_ns_start_decides.py OUT_DIR
        # OUT_DIR/ns-start-decides.png (1600x1000), the exact layer of the two maps, and OUT_DIR/counts.json

The second map is the first one plus a small smooth change. Asserted along every curve: the two are close everywhere, and equal nowhere.
"""
import json
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bpy  # noqa: E402
from mathutils import Vector  # noqa: E402
import blockout_classics as C  # noqa: E402
import exact  # noqa: E402
import scene as S  # noqa: E402

NAME = "ns-start-decides"
W, H, CURVES = 0.62, 0.42, 5                                 # one glass map; curves on it
VIOLET, BRASS, GLASS, GLASS_L, CAPE, CAPE_D = (0.42, 0.24, 0.6), (0.85, 0.55, 0.12), (0.86, 0.91, 0.93), (0.93, 0.96, 0.97), (0.5, 0.36, 0.64), (0.4, 0.28, 0.54)
WALL, WALL_D, FLOOR, FLOOR_D, OAK, OAK_D, SKY, FRONT, FRONT_D, GRASS, GRASS_D = (0.66, 0.53, 0.42), (0.6, 0.47, 0.37), (0.55, 0.42, 0.31), (0.5, 0.37, 0.27), (0.55, 0.39, 0.26), (0.38, 0.26, 0.18), (0.98, 0.86, 0.62), (0.55, 0.56, 0.64), (0.47, 0.48, 0.57), (0.62, 0.64, 0.42), (0.54, 0.57, 0.38)


def curve(k, u):
    """Height of curve k on the first map (part of the map's height, from its middle) at u in 0..1."""
    return -0.33 + 0.165 * k + 0.07 * math.sin(2 * math.pi * (0.8 * u + 0.09 * k)) + 0.03 * math.sin(2 * math.pi * (1.7 * u - 0.13 * k))


def change(k, u):
    """What the second map adds: a hair, never 0."""
    return 0.024 + 0.008 * math.sin(2 * math.pi * (u + 0.2 * k))


def hut():
    for k in range(-10, 11):
        S.box(f"board{k}", (0.45 * k, 0.8, -0.012), (0.44, 6, 0.024), FLOOR if k % 2 else FLOOR_D, bevel=0.004)
    S.box("under", (0, 0.8, -0.05), (10, 6, 0.04), FLOOR_D, bevel=0)
    wy, x0, x1, z0, z1 = 2.2, -1.95, 0.75, 0.85, 1.95       # the wide window
    S.box("wall-low", (-0.85, wy, z0 / 2), (4.5, 0.12, z0), WALL, bevel=0)
    S.box("wall-high", (0, wy, 2.6), (8, 0.12, 1.3), WALL, bevel=0)
    S.box("wall-left", (-3.0, wy, 1.4), (2.1, 0.12, 1.2), WALL, bevel=0)
    S.box("wall-mid", (1.06, wy, 1.3), (0.62, 0.12, 2.6), WALL, bevel=0)
    S.box("wall-right", (3.3, wy, 1.3), (1.9, 0.12, 2.6), WALL, bevel=0)
    for z in (z0, z1):
        S.box(f"frame-h{z}", ((x0 + x1) / 2, wy - 0.05, z), (x1 - x0 + 0.14, 0.12, 0.08), OAK_D, bevel=0.01)
    for x in (x0, (x0 + x1) / 2, x1):
        S.box(f"frame-v{x}", (x, wy - 0.05, (z0 + z1) / 2), (0.07, 0.1, z1 - z0), OAK_D, bevel=0.01)
    for x in (1.37, 2.35):                                   # the open door at the right
        S.box(f"door-post{x}", (x, wy - 0.05, 1.0), (0.09, 0.16, 2.0), OAK_D, bevel=0.01)
    S.box("door-top", (1.86, wy - 0.05, 1.98), (1.07, 0.16, 0.1), OAK_D, bevel=0.01)
    S.box("door", (2.42, wy - 0.55, 0.97), (0.06, 0.95, 1.9), OAK, bevel=0.01)
    S.box("slope", (0, 9, -0.3), (30, 13, 0.4), GRASS, rot=(4, 0, 0), bevel=0)
    for k in range(20):                                      # hills, and a front of cloud far off with low light under it
        S.sphere(f"hill{k}", (-12 + 1.3 * k, 15.5, 0.55), (1.6, 0.5, 0.75 + 0.2 * (k % 2)), GRASS_D)
        S.sphere(f"front{k}", (-14 + 1.5 * k, 20, 3.5 + 0.12 * (k % 3)), (1.9, 0.5, 0.75), FRONT if k % 2 else FRONT_D)
    S.box("desk", (-2.0, 1.55, 0.62), (1.0, 0.6, 0.06), OAK)
    for x in (-2.42, -1.58):
        S.box(f"desk-leg{x}", (x, 1.4, 0.3), (0.07, 0.07, 0.6), OAK_D)
    S.cyl("lamp-foot", (-2.05, 1.5, 0.67), 0.1, 0.03, BRASS)
    C.tube("lamp-arm", [(-2.05, 1.5, 0.68), (-2.1, 1.5, 0.9), (-1.95, 1.48, 1.08)], 0.012, BRASS)
    bpy.ops.mesh.primitive_cone_add(vertices=40, radius1=0.13, radius2=0.04, depth=0.13, location=(-1.92, 1.46, 1.05))
    S._finish(bpy.context.active_object, "lamp-shade", BRASS)
    S.pot("pot", 1.05, 1.75, 0, 0.17, 0.27)
    for k in range(12):
        a, b = 2 * math.pi * k / 12, 0.8 + 0.2 * math.cos(5 * k)
        p = lambda t, q: (1.05 + 0.3 * t * math.cos(a), 1.75 + 0.3 * t * math.sin(a), 0.27 + q * b)
        C.tube(f"leaf{k}", [p(0.1, 0), p(0.5, 0.3), p(1.0, 0.36), p(1.35, 0.24)], 0.022, C.GREEN if k % 2 else C.GREEN_D, [0.8, 1, 0.7, 0.15])


def world(name):
    bpy.context.view_layer.update()
    return bpy.data.objects[name].matrix_world.translation.copy()


def build():
    C.start(False)
    hut()
    C.tla((-0.55, 0.35, 0), 1.3, facing=0, aim_r=(98, -24, 0), aim_l=(98, -24, 0), tail=60)
    body = bpy.data.objects["tla-body"]
    bpy.ops.mesh.primitive_cone_add(vertices=48, radius1=0.3, radius2=0.14, depth=0.46)
    o = S._finish(bpy.context.active_object, "tla-cape", CAPE)
    o.parent, o.location, o.scale = body, (0, 0.0, 0.51), (1, 0.88, 1)
    o = C.torus("tla-hood", (0, 0.03, 0.74), 0.17, 0.055, CAPE_D, rot=(-8, 0, 0))      # the hood lies on the shoulders
    o.parent = body
    a, b = world("tla-hand-1"), world("tla-hand1")
    mid = (a + b) / 2 + Vector((0, -0.05, -0.13))
    over = []
    for n, (dx, dz, dy, c) in enumerate(((0.022, 0.02, 0.0, GLASS), (0.0, 0.0, -0.014, GLASS_L))):     # two panes, one on top of the other
        S.box(f"map{n}", mid + Vector((dx, dy, dz)), (W, 0.008, H), c, bevel=0)
        over.append(f"map{n}")
    lo, hi = 9.0, 0.0
    for k in range(CURVES):
        for n, c in ((0, BRASS), (1, VIOLET)):
            pts = []
            for i in range(61):
                u = i / 60
                pts.append(mid + Vector((W * (0.96 * u - 0.48), -0.022 - 0.002 * n, H * (curve(k, u) + (0 if n else change(k, u))))))
                lo, hi = min(lo, change(k, u)), max(hi, change(k, u))
            C.tube(f"line{n}{k}", pts, 0.0035, c)
            over.append(f"line{n}{k}")
    gap = min(curve(k + 1, i / 60) - curve(k, i / 60) for k in range(CURVES - 1) for i in range(61))
    print("change", round(lo, 4), round(hi, 4), "smallest distance between two curves of one map", round(gap, 4), "hands", [round(v, 2) for v in a])
    assert 0 < lo and hi < 0.4 * gap, "close everywhere, equal nowhere, and it is clear which two curves belong together"
    # Mācron at the open door holds the wind meter with three cups outside
    S.box("step", (1.72, 1.35, 0.06), (0.5, 0.4, 0.12), OAK, bevel=0.01)
    C.mac((1.72, 1.35, 0.12), 0.56, facing=-10, aim_r=(20, 18, 0), aim_l=(122, 36, 0), mood="happy")
    m = world("mac-hand_l")
    top = m + Vector((0.02, 0, 0.24))
    S.capsule("meter-stick", m + Vector((0, 0, -0.05)), top, 0.009, OAK_D)
    for k in range(3):
        t = math.radians(20 + 120 * k)
        e = top + Vector((0.1 * math.cos(t), 0.1 * math.sin(t), 0))
        S.capsule(f"meter-arm{k}", top, e, 0.005, BRASS)
        S.sphere(f"meter-cup{k}", e, (0.034, 0.034, 0.034), BRASS)
    for o in bpy.data.objects:
        if o.name.startswith(("map", "line", "leaf", "meter", "hill", "front", "frame", "lamp", "slope", "door", "wall")):
            o.display.show_shadows = False
    return over, round(lo * H, 4), round(hi * H, 4)


if __name__ == "__main__":
    os.makedirs(C.OUT, exist_ok=True)
    over, lo, hi = build()
    C.SKY = SKY
    bpy.context.scene.display.light_direction = Vector((0.3, 0.25, 0.92)).normalized()
    C.shot(NAME, (0.1, -3.1, 1.5), (0.08, 0.4, 0.95), 37)
    things = ["map1"] + [f"line{n}{k}" for n in (0, 1) for k in range(CURVES)]
    seen = {k: v["part_seen"] for k, v in exact.layers(C.OUT, NAME, things, over, bare=over).items()}
    print(seen)
    assert min(v for k, v in seen.items() if k.startswith("line")) > 0.8
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump({"maps": 2, "curvesOnEach": CURVES, "smallestDistanceM": lo, "largestDistanceM": hi, "windMeters": 1, "partSeen": seen, "size_px": [S.W, S.H]}, f, indent=1)
    print("ok:blockout", NAME)
