"""Block-out for the hero of `ns-space-same-height`: a pillar of equal clear rings, with the same whirl at the same place in each.

    blender-python lean/art/tools/blockout_ns_space_same_height.py OUT_DIR
        # OUT_DIR/ns-space-same-height.png (1600x1000), the exact layer of the pillar, and OUT_DIR/counts.json

Every ring is the same objects moved up by the same step. Asserted: that; and that the pillar leaves the picture at the top.
"""
import json
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bpy  # noqa: E402
from bpy_extras.object_utils import world_to_camera_view  # noqa: E402
from mathutils import Vector  # noqa: E402
import blockout_classics as C  # noqa: E402
import blockout_ns_space_slow as L  # noqa: E402  (its lathe)
import exact  # noqa: E402
import scene as S  # noqa: E402

NAME = "ns-space-same-height"
AT, R, STEP, RINGS, FOOT = Vector((0.12, 0.35, 0)), 0.4, 0.34, 9, 0.2       # place, radius, height of a ring, rings, top of the foot
DYE, DYE_D, WATER, FLOORW, GLASS, GLASS_L, STONE, STONE_D, YARD, YARD_D = (0.12, 0.56, 0.36), (0.08, 0.42, 0.27), (0.8, 0.88, 0.9), (0.88, 0.94, 0.95), (0.6, 0.72, 0.77), (0.94, 0.97, 0.98), (0.6, 0.62, 0.63), (0.52, 0.54, 0.56), (0.62, 0.63, 0.62), (0.56, 0.57, 0.57)
CAPE, CAPE_D, OAK, OAK_D, BRASS, RAIN, WALL, WALL_D, LEAF = (0.36, 0.5, 0.58), (0.28, 0.41, 0.49), (0.6, 0.42, 0.26), (0.44, 0.29, 0.17), (0.75, 0.57, 0.25), (0.82, 0.85, 0.87), (0.7, 0.68, 0.64), (0.64, 0.62, 0.58), (0.36, 0.5, 0.34)


def whirl(t, arm):
    """A spiral with two arms on the plate of a ring, t in 0..1 from the middle out."""
    a = math.pi * arm + 0.5 + 2 * math.pi * 1.05 * t
    r = 0.03 + 0.29 * t
    return r * math.cos(a), r * math.sin(a)


def pillar():
    over, shapes = [], []
    S.cyl("foot", AT + Vector((0, 0, FOOT / 2)), R + 0.14, FOOT, STONE)
    S.cyl("foot-low", AT + Vector((0, 0, 0.04)), R + 0.24, 0.08, STONE_D)
    for k in range(RINGS):
        z = FOOT + STEP * k
        here = []
        o = L.lathe(f"wall{k}", [(R, 0.0), (R, STEP)], WATER, AT + Vector((0, 0, z)), half=True)
        here.append(o.name)
        S.cyl(f"plate{k}", AT + Vector((0, 0, z + 0.008)), R, 0.016, FLOORW)
        C.torus(f"joint{k}", AT + Vector((0, 0, z + 0.008)), R + 0.004, 0.013, GLASS)
        for s in (-1, 1):
            S.capsule(f"edge{k}{s}", AT + Vector((s * R, 0, z)), AT + Vector((s * R, 0, z + STEP)), 0.006, GLASS)
        for arm in (0, 1):
            pts = [AT + Vector((*whirl(i / 40, arm), z + 0.026)) for i in range(41)]
            C.tube(f"dye{k}{arm}", pts, 0.02, DYE if arm else DYE_D, [1 - 0.8 * i / 40 for i in range(41)])
            shapes.append((k, arm, [(p.x, p.y, p.z - z) for p in pts]))
        over += here + [f"plate{k}", f"joint{k}", f"edge{k}-1", f"edge{k}1", f"dye{k}0", f"dye{k}1"]
    for k, arm, p in shapes:                                 # the same whirl at the same place in every ring
        q = next(s for j, a, s in shapes if j == 0 and a == arm)
        assert max(abs(u - v) for a, b in zip(p, q) for u, v in zip(a, b)) < 1e-6
    return over


def yard():
    S.box("under", (0, 2, -0.06), (14, 12, 0.04), YARD_D, bevel=0)
    for i in range(-9, 10):
        for j in range(-6, 7):
            S.box(f"flag{i}_{j}", (0.62 * i + 0.31 * (j % 2), 0.62 * j, -0.02), (0.605, 0.605, 0.04), YARD if (i + 2 * j) % 3 else YARD_D, bevel=0.006)
    wy = 3.4
    S.box("wall", (0, wy, 0.75), (14, 0.2, 1.5), WALL, bevel=0)
    S.box("wall-top", (0, wy, 1.54), (14, 0.34, 0.1), WALL_D, bevel=0.01)
    for k in range(16):
        S.sphere(f"tree{k}", (-9 + 1.2 * k, 8, 1.6 + 0.35 * (k % 2)), (0.95, 0.5, 1.0), LEAF)
    for j, x in enumerate((-2.35, 2.45)):
        S.pot(f"pot{j}", x, 2.3, 0, 0.24, 0.36)
        for k in range(12):
            a, b = 2 * math.pi * k / 12, 0.8 + 0.2 * math.cos(5 * k)
            p = lambda t, q: (x + 0.42 * t * math.cos(a), 2.3 + 0.42 * t * math.sin(a), 0.36 + q * b)
            C.tube(f"leaf{j}{k}", [p(0.1, 0), p(0.5, 0.36), p(1.0, 0.44), p(1.35, 0.3)], 0.028, C.GREEN if k % 2 else C.GREEN_D, [0.8, 1, 0.7, 0.15])


def world(name):
    bpy.context.view_layer.update()
    return bpy.data.objects[name].matrix_world.translation.copy()


def build():
    C.start(False)
    yard()
    over = pillar()
    # Tlatoāni at the left with the plumb line, which hangs straight down beside the pillar
    C.tla((-0.98, 0.1, 0), 1.3, facing=10, aim_r=(20, 10, 0), aim_l=(112, 4, 0), tail=-58)
    body = bpy.data.objects["tla-body"]
    bpy.ops.mesh.primitive_cone_add(vertices=48, radius1=0.3, radius2=0.14, depth=0.46)
    o = S._finish(bpy.context.active_object, "tla-cape", CAPE)
    o.parent, o.location, o.scale = body, (0, 0.0, 0.51), (1, 0.88, 1)
    o = C.torus("tla-hood", (0, 0.03, 0.74), 0.17, 0.055, CAPE_D, rot=(-8, 0, 0))
    o.parent = body
    h = world("tla-hand1") + Vector((0.0, -0.05, 0))
    S.capsule("plumb-line", h, Vector((h.x, h.y, 0.2)), 0.004, OAK_D)
    S.cyl("plumb-cap", (h.x, h.y, 0.19), 0.03, 0.03, BRASS)
    bpy.ops.mesh.primitive_cone_add(vertices=32, radius1=0.004, radius2=0.034, depth=0.09, location=(h.x, h.y, 0.13))
    S._finish(bpy.context.active_object, "plumb", BRASS)
    print("hand", [round(v, 2) for v in h])
    # a small ladder leans at the right; Mācron stands half way up on a rung
    foot, top = Vector((1.18, 0.02, 0)), Vector((0.62, 0.2, 2.5))
    side = Vector((0.55, 0.62, 0)).normalized() * 0.17
    for s in (-1, 1):
        S.capsule(f"ladder{s}", foot + s * side, top + s * side, 0.02, OAK)
    for k in range(9):
        p = foot.lerp(top, (k + 0.8) / 9.4)
        S.capsule(f"rung{k}", p - side, p + side, 0.014, OAK_D)
    p = foot.lerp(top, 2.8 / 9.4)
    C.mac((p.x + 0.02, p.y - 0.09, p.z + 0.012), 0.52, facing=-20, aim_r=(100, -6, 0), aim_l=(24, 20, 0), mood="curious")
    for o in bpy.data.objects:
        if o.name.startswith(("wall", "plate", "joint", "edge", "dye", "plumb", "leaf", "tree")):
            o.display.show_shadows = False
    return over


if __name__ == "__main__":
    os.makedirs(C.OUT, exist_ok=True)
    over = build()
    C.SKY = RAIN
    bpy.context.scene.display.light_direction = Vector((0.15, 0.15, 0.97)).normalized()
    C.shot(NAME, (0.05, -3.3, 1.75), (0.05, 0.2, 0.92), 36)
    sc = bpy.context.scene
    tops = [world_to_camera_view(sc, sc.camera, AT + Vector((0, 0, FOOT + STEP * k))).y for k in range(RINGS + 1)]
    assert tops[-1] > 1.05, "the pillar leaves the picture at the top"
    whole = [k for k in range(RINGS) if tops[k + 1] < 1]
    things = [f"dye{k}{a}" for k in whole for a in (0, 1)]
    seen = {k: v["part_seen"] for k, v in exact.layers(C.OUT, NAME, things, over, bare=over).items()}
    print("rings whole in the picture", len(whole), seen)
    assert len(whole) >= 4
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump({"pillars": 1, "ringsWholeInThePicture": len(whole), "ringHeightM": STEP, "leavesThePictureAtTheTop": True, "partSeen": seen, "size_px": [S.W, S.H]}, f, indent=1)
    print("ok:blockout", NAME)
