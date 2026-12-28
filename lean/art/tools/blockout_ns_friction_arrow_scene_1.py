"""Block-out for scene 1 of `ns-friction-arrow`: three bowls on the grass, stirred strongly, stirred weakly, and still.

    blender-python lean/art/tools/blockout_ns_friction_arrow_scene_1.py OUT_DIR

The stirring is one number per bowl. It sets how deep the surface dips and how long and strong the streaks are. Asserted: it falls from left
to right, and in the third bowl it is 0: a flat surface without any streak. Mācron stands at the still one.
"""
import json
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bpy  # noqa: E402
from mathutils import Vector  # noqa: E402
import blockout_classics as C  # noqa: E402
import blockout_ns_friction_arrow as H  # noqa: E402  (the hero: its hill top and colours)
import courtyard as yard  # noqa: E402
import exact  # noqa: E402
import scene as S  # noqa: E402

import blockout_ns_space_slow as K  # noqa: E402  (its lathe)

NAME = "ns-friction-arrow-scene-1"
BOWLS = [(-0.98, 1.0), (-0.12, 0.3), (0.74, 0.0)]            # place along the row, stirring
Y, R, BH, LEVEL = -0.28, 0.31, 0.24, 0.185
CLAY, CLAY_D, TEA, MILK = (0.75, 0.47, 0.34), (0.6, 0.35, 0.25), (0.72, 0.42, 0.2), (0.97, 0.9, 0.76)


def ground(x, y):
    return -9 + 9 * math.sqrt(1 - ((x - 0.2) / 16) ** 2 - ((y - 1) / 9) ** 2)


def bowl(k, x, stir):
    p = Vector((x, Y, ground(x, Y) + 0.005))
    out = lambda z: 0.13 + (R - 0.13) * math.sin(math.pi / 2 * min(1, z / BH)) ** 0.8
    n = [f"bowl{k}", f"bowl-rim{k}", f"tea{k}"]
    K.lathe(n[0], [(0.12, 0.0)] + [(out(BH * i / 14), BH * i / 14) for i in range(1, 15)] + [(R - 0.022, BH), (out(LEVEL) - 0.024, LEVEL - 0.01), (0.1, 0.03)], CLAY, p)
    C.torus(n[1], p + Vector((0, 0, BH)), R - 0.011, 0.013, CLAY_D)
    r = out(LEVEL) - 0.018
    top = lambda q: LEVEL + 0.055 * stir * ((q / r) ** 2 - 1)             # deeper in the middle, the more it is stirred
    K.lathe(n[2], [(0.02, LEVEL - 0.08), (r, top(r) - 0.004)] + [(r * i / 24, top(r * i / 24)) for i in range(24, 0, -1)], TEA, p)
    lines = []
    if stir > 0:                                             # streaks of milk, all in the same sense round the middle
        for j, q in enumerate((0.17, 0.33, 0.5, 0.67, 0.84)):
            for h in range(3):
                a0, ln = 47 * j + 120 * h, 100 * stir ** 0.75
                lines.append([p + Vector((r * (q - 0.05 * i / 20) * math.cos(math.radians(a0 + ln * i / 20)), r * (q - 0.05 * i / 20) * math.sin(math.radians(a0 + ln * i / 20)), top(r * (q - 0.05 * i / 20)) + 0.003)) for i in range(21)])
        cu = bpy.data.curves.new("streaks", "CURVE")
        cu.dimensions, cu.bevel_depth, cu.use_fill_caps = "3D", 0.0028 + 0.004 * stir, True
        for pts in lines:
            sp = cu.splines.new("POLY")
            sp.points.add(len(pts) - 1)
            for i, (q, v) in enumerate(zip(sp.points, pts)):
                q.co, q.radius = (*v, 1), 0.2 + 0.8 * math.sin(math.pi * (i + 0.5) / len(pts)) ** 0.6
        cu.materials.append(S.mat(MILK))
        bpy.context.scene.collection.objects.link(bpy.data.objects.new(f"streaks{k}", cu))
        n.append(f"streaks{k}")
    length = sum((b - a).length for pts in lines for a, b in zip(pts, pts[1:]))
    return n, length


def build():
    C.start(False)
    H.hill()
    for o in list(bpy.data.objects):                         # no tuft in front of the bowls
        if o.name.startswith("grass1"):
            bpy.data.objects.remove(o, do_unlink=True)
    over, lengths = [], []
    for k, (x, stir) in enumerate(BOWLS):
        n, ln = bowl(k, x, stir)
        over += n
        lengths.append(round(ln, 2))
    assert lengths[0] > 2 * lengths[1] > 0 and lengths[2] == 0, "less and less stirred, and nothing in the third"
    C.tla((-0.62, 0.85, ground(-0.62, 0.85)), 1.25, facing=10, aim_r=(108, 24, 0), aim_l=(20, 12, 0), tail=44, head_tilt=3)
    yard.tail_out(-1)
    body = bpy.data.objects["tla-body"]
    bpy.ops.mesh.primitive_cone_add(vertices=48, radius1=0.285, radius2=0.14, depth=0.56)
    o = S._finish(bpy.context.active_object, "tla-coat", H.UMBER_D)
    o.parent, o.location, o.scale = body, (0, 0.0, 0.46), (1, 0.87, 1)
    for o in list(bpy.data.objects):
        if o.name.startswith(("tla-step", "tla-hem2")):
            bpy.data.objects.remove(o, do_unlink=True)
    h = H.world("tla-hand-1")
    S.capsule("spoon", h + Vector((0.02, 0.0, -0.1)), h + Vector((-0.06, -0.03, 0.3)), 0.011, H.POLE)      # out of the bowls
    S.sphere("spoon-bowl", h + Vector((-0.068, -0.033, 0.34)), (0.036, 0.016, 0.052), H.POLE)
    mx, my = 1.4, 0.9
    C.mac((mx, my, ground(mx, my)), 0.56, facing=-40, aim_r=(20, 16, 0), aim_l=(20, 16, 0), mood="happy")
    near = [abs(mx - x) for x, _ in BOWLS]
    assert min(near) == near[2], "Mācron stands at the still bowl"
    for o in bpy.data.objects:
        if o.name.startswith(("cloud", "far", "grass", "bowl", "tea", "streaks", "spoon")):
            o.display.show_shadows = False
    return over, lengths


if __name__ == "__main__":
    S.W, S.H = 1200, 750
    os.makedirs(C.OUT, exist_ok=True)
    over, lengths = build()
    C.SKY = H.SKY
    bpy.context.scene.display.light_direction = Vector((0.25, 0.3, 0.92)).normalized()
    C.shot(NAME, (0.0, -2.9, 1.65), (0.0, 0.2, 0.5), 37)
    seen = {k: v["part_seen"] for k, v in exact.layers(C.OUT, NAME, ["tea0", "tea1", "tea2", "streaks0", "streaks1"], over, bare=over).items()}
    print(lengths, seen)
    gap = exact.apart(C.OUT, NAME)
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump({"bowls": 3, "stirring": [s for _, s in BOWLS], "streakLengthM": lengths, "partSeen": seen, "gapToTheFriends_px": gap, "size_px": [S.W, S.H]}, f, indent=1)
    print("ok:blockout", NAME)
