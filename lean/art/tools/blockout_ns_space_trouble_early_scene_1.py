"""Block-out for scene 1 of `ns-space-trouble-early`: a jar with one small hole on the boat; the water drips into a bowl.

    blender-python lean/art/tools/blockout_ns_space_trouble_early_scene_1.py OUT_DIR

The water in the jar is the energy. Asserted: one jar, one hole; the level is low, not zero, and above the hole; the water that is missing
in the jar fits into the bowl and is there.
"""
import json
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bpy  # noqa: E402
from mathutils import Vector  # noqa: E402
import blockout_classics as C  # noqa: E402
import blockout_ns_space_trouble_early as H  # noqa: E402  (the hero: its canal, boat and colours)
import courtyard as Y  # noqa: E402
import exact  # noqa: E402
import scene as S  # noqa: E402

import blockout_ns_space_slow as K  # noqa: E402  (its lathe)

NAME = "ns-space-trouble-early-scene-1"
JR, JH, FULL, LOW, HOLE = 0.13, 0.4, 0.34, 0.085, 0.045       # jar: radius, height, level at the start, level now, height of the hole
BR, BH = 0.28, 0.125                                          # bowl: radius of the ball that it is cut from, height
WATER_C, WATER_L, GLASS, CLAY, CLAY_D = (0.3, 0.6, 0.82), (0.62, 0.84, 0.95), (0.74, 0.82, 0.86), (0.8, 0.5, 0.36), (0.66, 0.39, 0.28)


def jar(p):
    K.lathe("jar-wall", [(JR - 0.02, 0.004), (JR, 0.03), (JR, JH - 0.05), (JR - 0.02, JH - 0.02), (JR - 0.02, JH)], GLASS, p, half=True)
    r = JR - 0.01
    K.lathe("jar-water", [(r - 0.015, 0.012), (r, 0.032), (r, LOW)], WATER_C, p)
    C.torus("jar-level", p + Vector((0, 0, LOW)), r - 0.002, 0.004, WATER_L)
    C.torus("jar-rim", p + Vector((0, 0, JH)), JR - 0.02, 0.008, GLASS)
    C.torus("jar-foot", p + Vector((0, 0, 0.008)), JR - 0.018, 0.008, GLASS)
    for s in (-1, 1):
        S.capsule(f"jar-side{s}", p + Vector((s * JR, 0, 0.03)), p + Vector((s * JR, 0, JH - 0.05)), 0.004, GLASS)
    u = Vector((math.cos(math.radians(-25)), math.sin(math.radians(-25)), 0))
    h = p + u * JR + Vector((0, 0, HOLE))
    o = S.cyl("jar-hole", h, 0.013, 0.012, (0.12, 0.2, 0.28))
    o.rotation_euler = u.to_track_quat("Z", "Y").to_euler()
    return h, u


def bowl(p):
    """A clay bowl; how high the water stands follows from the water that has left the jar."""
    gone = math.pi * (JR - 0.01) ** 2 * (FULL - LOW)
    prof = lambda z: BR * math.sqrt(1 - (1 - z / BH * 0.92) ** 2) if z > 0 else 0.05
    vol, z = 0.0, 0.0
    while vol < gone:
        z += BH / 400
        vol += math.pi * (prof(z) - 0.012) ** 2 * BH / 400
        assert z < 0.95 * BH, "the bowl is large enough"
    K.lathe("bowl", [(0.07, 0.0), (0.075, 0.006)] + [(max(prof(BH * i / 14), 0.08), BH * i / 14) for i in range(1, 15)] + [(prof(BH) - 0.012, BH), (prof(z) - 0.012, z)], CLAY, p)
    K.lathe("bowl-water", [(prof(z) - 0.013, z - 0.004), (prof(z) - 0.013, z + 0.001)], WATER_C, p)
    C.torus("bowl-rim", p + Vector((0, 0, BH)), prof(BH) - 0.006, 0.008, CLAY_D)
    return p.z + z


def drops(h, u, floor):
    n = 4
    for k in range(n):
        t = 0.1 + 0.8 * k / (n - 1)                          # they fall: the gaps grow
        q = h + u * (0.014 + 0.115 * t) + Vector((0, 0, -0.012 - (h.z - floor - 0.035) * t ** 2))
        S.sphere(f"drop{k}", q, (0.0095, 0.0095, 0.014), WATER_L)
    return h + u * 0.064


def build():
    C.start(False)
    H.canal()
    for o in list(bpy.data.objects):
        if o.name.startswith("tuft"):
            bpy.data.objects.remove(o, do_unlink=True)
    H.BOAT, H.LEN, H.WID = Vector((0.35, 0.12, H.WATER)), 2.7, 0.86
    H.boat()
    x, y, top = H.BOAT.x + 0.08, H.BOAT.y - 0.08, H.WATER + 0.3
    S.box("board", (x + 0.12, y + 0.08, top - 0.02), (1.0, 1.24, 0.04), H.OAK_L, bevel=0.008)
    S.cyl("block", (x - 0.12, y, top + 0.0725), 1.5 * JR, 0.145, (0.86, 0.83, 0.76))
    h, u = jar(Vector((x - 0.12, y, top + 0.145)))
    at = h + u * (1.5 * JR + BR + 0.012 - JR)
    level = bowl(Vector((at.x, at.y, top)))
    drops(h, u, level)
    C.tla((H.BOAT.x - 0.98, H.BOAT.y + 0.12, H.WATER + 0.03), 1.12, facing=30, aim_r=(48, 4, 0), aim_l=(48, 4, 0), tail=20, head_turn=6)
    Y.tail_out(-1, 1.4)
    for o in list(bpy.data.objects):
        if o.name.startswith(("tla-toe", "tla-foot", "tla-thigh")):
            bpy.data.objects.remove(o, do_unlink=True)
    body = bpy.data.objects["tla-body"]
    bpy.ops.mesh.primitive_cone_add(vertices=48, radius1=0.3, radius2=0.125, depth=0.36)
    o = S._finish(bpy.context.active_object, "tla-cape", H.CAPE)
    o.parent, o.location, o.scale = body, (0, 0.035, 0.56), (1, 0.86, 1)
    C.mac((H.BOAT.x + H.LEN / 2 - 0.19, H.BOAT.y, H.WATER + 0.245), 0.52, facing=-56, aim_r=(20, 16, 0), aim_l=(20, 16, 0), mood="curious")
    for o in bpy.data.objects:
        if o.name.startswith(("jar", "block", "bowl", "drop", "tree", "hill")):
            o.display.show_shadows = False
    assert 0 < HOLE + 0.013 < LOW < 0.3 * FULL, "nearly empty, not empty, and the hole is under water"
    assert sum(o.name.startswith("jar-hole") for o in bpy.data.objects) == 1
    return [o.name for o in bpy.data.objects if o.name.startswith(("jar", "block", "bowl", "drop"))]


if __name__ == "__main__":
    S.W, S.H = 1200, 750
    os.makedirs(C.OUT, exist_ok=True)
    over = build()
    C.SKY = H.SKY
    bpy.context.scene.display.light_direction = Vector((0.35, 0.3, 0.88)).normalized()
    C.shot(NAME, (0.24, -2.9, 1.45), (0.24, 0.2, 0.5), 33.5)
    seen = {k: v["part_seen"] for k, v in exact.layers(C.OUT, NAME, ["jar-water", "jar-hole", "drop0", "bowl"], over, bare=over).items()}
    print(seen)
    assert seen["jar-hole"] > 0.4, "the hole is seen"
    gap = exact.apart(C.OUT, NAME)
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump({"jars": 1, "holes": 1, "bowls": 1, "drops": 4, "levelPartOfTheStart": round(LOW / FULL, 2), "partSeen": seen, "gapToTheFriends_px": gap, "size_px": [S.W, S.H]}, f, indent=1)
    print("ok:blockout", NAME)
