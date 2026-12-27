"""Block-out for the hero of `ns-scaling`: a big plate and a small plate with the same painted spiral.

    blender-python lean/art/tools/blockout_ns_scaling.py OUT_DIR

The small plate is a copy of the big one. Asserted: the same meshes, used twice, once at half the size, without a turn; three arms on each.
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
import blockout_ns_space_slow as L  # noqa: E402  (its lathe)
import exact  # noqa: E402
import scene as S  # noqa: E402

NAME = "ns-scaling"
S.W, S.H = 1600, 1000
TOP, ZOOM = 0.5, 0.5
BIG, SMALL = Vector((-0.5, -0.12, TOP)), Vector((0.42, -0.2, TOP))
GLAZE, GLAZE_D, CLAY, WHITE, WOOD, IRON, BRASS = (0.13, 0.4, 0.66), (0.09, 0.28, 0.5), (0.72, 0.47, 0.32), (0.97, 0.97, 0.94), (0.55, 0.36, 0.22), (0.45, 0.48, 0.52), (0.82, 0.63, 0.28)
LIGHT = (0.95, 0.93, 0.84)


def arm(k):
    """One arm of the spiral, for a plate of radius 0.5."""
    n, vs = 90, []
    p = lambda t: Vector(((0.045 + 0.32 * t) * math.cos(4.3 * t + 2 * math.pi * k / 3), (0.045 + 0.32 * t) * math.sin(4.3 * t + 2 * math.pi * k / 3), 0.0375))
    for i in range(n + 1):
        t = i / n
        u = (p(t + 0.004) - p(t - 0.004)).normalized()
        s = Vector((-u.y, u.x, 0)) * 0.021 * min(1, 0.35 + 5 * t, 0.12 + 5 * (1 - t))
        vs += [p(t) + s, p(t) - s]
    me = bpy.data.meshes.new(f"arm{k}")
    me.from_pydata(vs, [], [(2 * i, 2 * i + 1, 2 * i + 3, 2 * i + 2) for i in range(n)])
    me.materials.append(S.mat(WHITE))
    o = bpy.data.objects.new(f"big-arm{k}", me)
    bpy.context.scene.collection.objects.link(o)
    o.location = BIG
    return o


def plates():
    z = Vector((0, 0, 0))
    L.lathe("big-plate", [(0.3, 0.0), (0.33, 0.012), (0.49, 0.062), (0.5, 0.068), (0.488, 0.073), (0.47, 0.062), (0.385, 0.029), (0.001, 0.029)], CLAY, BIG)
    L.lathe("big-glaze", [(0.38, 0.031), (0.482, 0.0715), (0.476, 0.0725), (0.4, 0.0385), (0.385, 0.0345), (0.001, 0.0345)], GLAZE, BIG)
    parts = [bpy.data.objects["big-plate"], bpy.data.objects["big-glaze"]] + [arm(k) for k in range(3)]
    bpy.context.view_layer.update()
    for o in parts:
        c = o.copy()                                         # the same mesh
        c.name = o.name.replace("big", "small")
        bpy.context.scene.collection.objects.link(c)
        c.location = SMALL + (o.location - BIG) * ZOOM
        c.scale = tuple(v * ZOOM for v in o.scale)
    bpy.context.view_layer.update()
    for o in parts:
        c = bpy.data.objects[o.name.replace("big", "small")]
        assert c.data is o.data and tuple(c.rotation_euler) == tuple(o.rotation_euler)
        assert all(((c.matrix_world @ v.co - SMALL) - (o.matrix_world @ v.co - BIG) * ZOOM).length < 1e-5 for v in o.data.vertices), "an exact copy at half the size"
    assert (BIG - SMALL).length > 0.5 * (1 + ZOOM) + 0.05, "the plates lie apart"
    return [o.name for o in bpy.data.objects if o.name.startswith(("big", "small"))]


def build():
    C.start(False)
    P.EVENING = LIGHT
    P.room()
    for o in list(bpy.data.objects):
        if o.name.startswith(("floorpot", "basket", "tree")):
            bpy.data.objects.remove(o, do_unlink=True)
    S.bench(TOP, (2.6, 1.4), y=0.05)
    over = plates()
    C.tla((-0.2, 1.06, 0), 1.32, facing=10, aim_r=(24, 12, 0), aim_l=(84, 22, 0), tail=-56)
    bpy.context.view_layer.update()
    h = bpy.data.objects["tla-hand1"].matrix_world.translation + Vector((0, -0.03, 0))
    u = Vector((0.5, -0.2, 0.62)).normalized()               # a round lens on a handle, held up beside the head, over no plate
    S.capsule("lens-handle", h - u * 0.07, h + u * 0.11, 0.014, WOOD)
    C.torus("lens-ring", h + u * 0.235, 0.12, 0.013, BRASS, rot=(78, 0, 14))
    over += ["lens-handle", "lens-ring"]
    C.mac((0.93, -0.06, TOP), 0.54, facing=-52, aim_r=(84, 0, 0), aim_l=(20, 16, 0), mood="happy")
    bpy.context.view_layer.update()
    m = bpy.data.objects["mac-hand_r"].matrix_world.translation + Vector((-0.015, -0.01, 0.0))
    top = m + Vector((-0.01, 0, 0.045))
    S.sphere("div-hinge", top, (0.02,) * 3, BRASS)
    for k, (dx, dy) in enumerate(((-0.13, 0.0), (0.035, -0.05))):     # an open pair of dividers over the small plate
        S.capsule(f"div-leg{k}", top, top + Vector((dx, dy, -0.2)), 0.008, IRON)
        over.append(f"div-leg{k}")
    over.append("div-hinge")
    for o in bpy.data.objects:
        if o.name in over or o.name.startswith(("plank", "shelf", "pot", "leaf")):
            o.display.show_shadows = False
    arms = [f"{n}-arm{k}" for n in ("big", "small") for k in range(3)]
    return over, arms, {"plates": 2, "armsOnEach": 3, "smallOverBig": ZOOM, "lenses": 1, "dividers": 1}


if __name__ == "__main__":
    os.makedirs(C.OUT, exist_ok=True)
    over, ask, facts = build()
    hands = [C.holding("tla", 1), C.holding("mac", -1)]      # the lens and the dividers
    C.SKY = LIGHT
    bpy.context.scene.display.light_direction = Vector(((0.35, 0.2, 0.92))).normalized()
    C.shot(NAME, (0.05, -2.75, 2.35), (0.05, 0.2, 0.72), 35)
    seen = {k: v["part_seen"] for k, v in exact.layers(C.OUT, NAME, ask, over + hands, bare=over).items()}
    print(seen)
    assert min(seen.values()) > 0.75
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump({**facts, "partSeen": seen, "size_px": [S.W, S.H]}, f, indent=1)
    print("ok:blockout", NAME)
