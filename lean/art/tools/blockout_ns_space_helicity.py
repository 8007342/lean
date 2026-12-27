"""Block-out for the hero of `ns-space-helicity`: two glass cylinders at the two sides of a mirror, with ribbons that wind in opposite ways.

    blender-python lean/art/tools/blockout_ns_space_helicity.py OUT_DIR
        # OUT_DIR/ns-space-helicity.png (1600x1000), the exact layer of cylinders and ribbons, and OUT_DIR/counts.json

The mirror stands in the plane x = 0. The ribbon at the right is the mirror picture of the one at the left, point by point. Asserted: that,
and that the left one winds like a right-handed corkscrew everywhere, the right one like a left-handed one (sign of the turning of the curve).
"""
import json
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bpy  # noqa: E402
from mathutils import Vector  # noqa: E402
import blockout_classics as C  # noqa: E402
import blockout_ns_space_slow as L  # noqa: E402  (its lathe)
import exact  # noqa: E402
import scene as S  # noqa: E402

NAME = "ns-space-helicity"
TOP, X, R, HIGH = 0.42, 0.42, 0.2, 0.84                      # table; place, radius and height of a cylinder
FOOT = TOP + 0.03
CRIMSON, CRIMSON_D, WATER, GLASS, SILVER, SILVER_D, PALE = (0.8, 0.12, 0.2), (0.55, 0.07, 0.14), (0.82, 0.91, 0.95), (0.68, 0.81, 0.87), (0.78, 0.83, 0.88), (0.6, 0.66, 0.73), (0.88, 0.94, 0.97)
SCARF, CREAM, OAK, OAK_D, WALL, WALL_D, FLOOR, SNOW = (0.15, 0.5, 0.48), (0.96, 0.92, 0.82), (0.6, 0.42, 0.26), (0.44, 0.29, 0.17), (0.7, 0.72, 0.76), (0.64, 0.66, 0.71), (0.5, 0.44, 0.4), (0.93, 0.96, 0.99)


def screw(s, side):
    """The middle line of the ribbon at the part s of the height; side -1 left, 1 its mirror picture. Right-handed at the left."""
    a = 0.7 + 2 * math.pi * 2.35 * s
    r = 0.05 + 0.085 * math.sin(math.pi * (0.12 + 0.76 * s))
    return Vector((side * (X - r * math.cos(a)), r * math.sin(a), FOOT + 0.07 + 0.66 * s))


def band(name, side):
    """A flat ribbon: it stands upright and follows the middle line, darker on its inner side."""
    n, w = 150, 0.034
    mid = [screw(i / n, side) for i in range(n + 1)]
    axis = Vector((side * X, 0, 0))
    for layer, off, c in (("out", 0.002, CRIMSON), ("in", -0.002, CRIMSON_D)):
        vs = []
        for i, p in enumerate(mid):
            out = Vector((p.x - axis.x, p.y, 0)).normalized()
            taper = w * (0.35 + 0.65 * math.sin(math.pi * i / n) ** 0.4)
            vs += [p + out * off - Vector((0, 0, taper)), p + out * off + Vector((0, 0, taper))]
        me = bpy.data.meshes.new(f"{name}-{layer}")
        me.from_pydata(vs, [], [(2 * i, 2 * i + 2, 2 * i + 3, 2 * i + 1) for i in range(n)])
        me.materials.append(S.mat(c))
        o = bpy.data.objects.new(f"{name}-{layer}", me)
        bpy.context.scene.collection.objects.link(o)
        for p in me.polygons:
            p.use_smooth = True


def handed(side):
    """The sign of (p' x p'') . p''' along the curve: + for a right-handed screw."""
    h, signs = 1e-3, set()
    for i in range(5, 96):
        s = i / 100
        p = [screw(s + k * h, side) for k in (-2, -1, 0, 1, 2)]
        d1, d2 = (p[3] - p[1]) / (2 * h), (p[3] - 2 * p[2] + p[1]) / h ** 2
        d3 = (p[4] - 2 * p[3] + 2 * p[1] - p[0]) / (2 * h ** 3)
        signs.add(d1.cross(d2).dot(d3) > 0)
    assert len(signs) == 1, "the same sense all along"
    return 1 if signs.pop() else -1


def glasses():
    over = []
    for side, n in ((-1, "left"), (1, "right")):
        at = (side * X, 0, FOOT)
        L.lathe(f"glass-{n}", [(R, 0.0), (R, HIGH)], PALE, at, half=True)
        L.lathe(f"water-{n}", [(R - 0.004, 0.0), (R - 0.004, HIGH - 0.07)], WATER, at, half=True)
        S.cyl(f"bottom-{n}", (side * X, 0, FOOT - 0.01), R + 0.02, 0.04, GLASS)
        C.torus(f"lip-{n}", (side * X, 0, FOOT + HIGH), R, 0.008, GLASS)
        C.torus(f"level-{n}", (side * X, 0, FOOT + HIGH - 0.07), R - 0.004, 0.0035, GLASS)
        for s in (-1, 1):
            S.capsule(f"edge-{n}{s}", (side * X + s * R, 0, FOOT), (side * X + s * R, 0, FOOT + HIGH), 0.006, GLASS)
        band(f"ribbon-{n}", side)
        over += [f"{k}-{n}" for k in ("glass", "water", "bottom", "lip", "level", "ribbon")][:-1] + [f"edge-{n}{s}" for s in (-1, 1)] + [f"ribbon-{n}-out", f"ribbon-{n}-in"]
    assert all((Vector((-screw(i / 100, -1).x, screw(i / 100, -1).y, screw(i / 100, -1).z)) - screw(i / 100, 1)).length < 1e-9 for i in range(101)), "mirror pictures"
    assert handed(-1) == 1 and handed(1) == -1, "the two ribbons wind in opposite ways"
    return over


def alcove():
    S.box("floor", (0, 1, -0.02), (12, 9, 0.04), FLOOR, bevel=0)
    wy = 2.0
    S.box("wall", (0, wy + 0.06, 1.5), (12, 0.04, 3.6), WALL_D, bevel=0)
    for k in range(-9, 10):
        S.box(f"plank{k}", (0.6 * k, wy, 1.5), (0.59, 0.06, 3.6), WALL if k % 2 else WALL_D, bevel=0.004)
    S.box("window", (0, wy - 0.05, 2.12), (1.7, 0.03, 0.6), SNOW, bevel=0)
    for x in (-0.85, 0, 0.85):
        S.box(f"bar-v{x}", (x, wy - 0.09, 2.12), (0.06, 0.06, 0.66), OAK_D, bevel=0.006)
    for z in (1.82, 2.42):
        S.box(f"bar-h{z}", (0, wy - 0.09, z), (1.76, 0.06, 0.06), OAK_D, bevel=0.006)
    S.bench(TOP, (2.7, 0.95), y=0.0)
    # the standing mirror, seen on its edge: it stands in the plane between the two cylinders
    S.box("mirror-foot", (0, 0.02, TOP + 0.02), (0.2, 0.84, 0.04), OAK_D, bevel=0.008)
    S.box("mirror", (0, 0.02, TOP + 0.5), (0.022, 0.78, 0.92), SILVER, bevel=0.004)
    S.box("mirror-front", (0, -0.38, TOP + 0.5), (0.045, 0.03, 0.98), OAK, bevel=0.006)
    S.box("mirror-top", (0, 0.02, TOP + 0.975), (0.045, 0.82, 0.03), OAK, bevel=0.006)


def world(name):
    bpy.context.view_layer.update()
    return bpy.data.objects[name].matrix_world.translation.copy()


def build():
    C.start(False)
    alcove()
    over = glasses() + ["mirror", "mirror-foot", "mirror-front", "mirror-top"]      # the mirror stands exactly in the middle
    # Tlatoāni at the right behind the table with the hand mirror beside the right cylinder
    C.tla((1.06, 0.55, 0), 1.3, facing=-14, aim_r=(84, 0, 0), aim_l=(20, 10, 0), tail=56)
    body = bpy.data.objects["tla-body"]
    for k in range(2):
        o = C.torus(f"tla-scarf{k}", (0, -0.03, 0.735 - 0.055 * k), 0.155 + 0.012 * k, 0.042, SCARF if k else CREAM, rot=(8, 0, 0))
        o.parent = body
    h = world("tla-hand-1")
    m = h + Vector((0.05, -0.05, 0.19))
    S.capsule("hand-mirror-stick", h + Vector((-0.015, -0.05, -0.06)), m - Vector((0.02, 0, 0.09)), 0.013, OAK_D)
    C.torus("hand-mirror-ring", m, 0.085, 0.013, OAK, rot=(90, 0, 0))
    S.cyl("hand-mirror-glass", m, 0.08, 0.008, SILVER).rotation_euler = (math.radians(90), 0, 0)
    # Mācron on a block at the left with the wand above the left cylinder
    S.box("stand", (-0.98, -0.02, TOP + 0.2), (0.4, 0.4, 0.4), OAK, bevel=0.012)
    C.mac((-0.98, -0.04, TOP + 0.4), 0.52, facing=24, aim_r=(20, 20, 0), aim_l=(108, 16, 0), mood="happy")
    w = world("mac-hand_l")
    tip = Vector((-X, 0.0, FOOT + HIGH + 0.03))
    S.capsule("wand", w + (w - tip).normalized() * 0.06, tip, 0.009, OAK_D)
    print("hands", [round(v, 2) for v in h], [round(v, 2) for v in w])
    for o in bpy.data.objects:
        if o.name.startswith(("ribbon", "glass", "water", "edge", "lip", "level", "wand", "hand-mirror", "window", "bar", "plank")):
            o.display.show_shadows = False
    return over


if __name__ == "__main__":
    os.makedirs(C.OUT, exist_ok=True)
    over = build()
    C.SKY = SNOW
    bpy.context.scene.display.light_direction = Vector((0.15, 0.2, 0.96)).normalized()
    C.shot(NAME, (-0.62, -3.35, 1.4), (0.06, 0.1, 0.9), 36)
    things = [f"ribbon-{n}-{k}" for n in ("left", "right") for k in ("out", "in")] + ["water-left", "water-right"]
    seen = {k: v["part_seen"] for k, v in exact.layers(C.OUT, NAME, things, over, bare=over).items()}
    print(seen)
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump({"cylinders": 2, "ribbons": 2, "handedness": {"left": "right-handed", "right": "left-handed"}, "mirrors": {"standing": 1, "inTheHand": 1}, "partSeen": seen, "size_px": [S.W, S.H]}, f, indent=1)
    print("ok:blockout", NAME)
