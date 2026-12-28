"""Block-out for scene 1 of `ns-scaling`: one ladle of glaze, poured into a flat dish, a soup bowl and a deep pot.

    blender-python lean/art/tools/blockout_ns_scaling_scene_1.py OUT_DIR

All three vessels have straight walls, so the level is volume / area. Asserted: the same volume in each; clearly different depths; one ladle.
The blue line outside each vessel is the level inside it.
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
import courtyard as K  # noqa: E402
import exact  # noqa: E402
import scene as S  # noqa: E402

NAME = "ns-scaling-scene-1"
S.W, S.H = 1200, 750
TOP, Y = 0.45, -0.12
VESSELS = [("dish", -0.62, 0.31, 0.085), ("bowl", 0.06, 0.2, 0.19), ("pot", 0.58, 0.135, 0.4)]     # place, inner radius, depth
VOLUME = math.pi * 0.31 ** 2 * 0.045
GLAZE, GLAZE_D, CLAY, CLAY_D, WOOD, WOOD_D, APRON, LIGHT = (0.2, 0.5, 0.72), (0.12, 0.34, 0.56), (0.86, 0.66, 0.5), (0.72, 0.5, 0.36), (0.6, 0.42, 0.26), (0.42, 0.28, 0.17), (0.62, 0.45, 0.33), (0.95, 0.93, 0.84)


def vessels():
    over, level = [], {}
    for n, x, r, h in VESSELS:
        z = TOP + 0.02
        level[n] = VOLUME / (math.pi * r * r)
        assert level[n] < 0.8 * h
        w = 0.018
        L.lathe(n, [(r + w - 0.01, -0.02), (r + w, 0.0), (r + w, h), (r + w / 2, h + 0.008), (r, h), (r, level[n] - 0.002)], CLAY, (x, Y, z))
        S.cyl(f"{n}-glaze", (x, Y, z + level[n]), r - 0.001, 0.004, GLAZE, verts=72)
        C.torus(f"{n}-mark", (x, Y, z + level[n]), r + w + 0.001, 0.0055, GLAZE_D)
        over += [n, f"{n}-glaze", f"{n}-mark"]
    d = [h for _, _, _, h in VESSELS]
    assert d[1] > 2 * d[0] and d[2] > 2 * d[1], "three clearly different depths"
    assert level["pot"] > 2 * level["bowl"] > 4 * level["dish"]
    return over, {k: round(v, 3) for k, v in level.items()}


def world(name):
    bpy.context.view_layer.update()
    return bpy.data.objects[name].matrix_world.translation.copy()


def build():
    C.start(False)
    P.EVENING = LIGHT
    P.room()
    for o in list(bpy.data.objects):
        if o.name.startswith(("floorpot", "basket")):
            bpy.data.objects.remove(o, do_unlink=True)
    S.bench(TOP, (2.7, 1.0), y=0.0)
    over, level = vessels()
    # Tlatoāni on the floor behind the table, with the brush in its hand
    C.tla((-0.42, 2.2, 0), 1.24, facing=8, aim_r=(24, 10, 0), aim_l=(24, 14, 0), tail=-58)
    K.tail_out(-1, 1.4)
    h = world("tla-hand1")
    tip = h + Vector((0.05, -0.05, -0.26))                    # the brush hangs in its hand
    S.capsule("brush", h + (h - tip).normalized() * 0.1, h.lerp(tip, 0.75), 0.01, WOOD)
    S.capsule("brush-hair", h.lerp(tip, 0.75), h.lerp(tip, 0.98), 0.014, GLAZE_D)
    # Mācron on a block at the right holds the one ladle over the pot
    S.box("stand", (1.06, 0.02, TOP + 0.14), (0.36, 0.36, 0.28), WOOD, bevel=0.012)
    C.mac((1.06, 0.0, TOP + 0.28), 0.5, facing=-34, aim_r=(98, 4, 0), aim_l=(20, 20, 0), mood="happy")
    m = world("mac-hand_r")
    cup = Vector((0.6, Y, TOP + 0.6))
    L.lathe("ladle", [(0.02, -0.045), (0.045, -0.03), (0.058, 0.0), (0.058, 0.02), (0.05, 0.02), (0.05, 0.008)], WOOD_D, cup)
    S.cyl("ladle-glaze", cup + Vector((0, 0, 0.012)), 0.05, 0.003, GLAZE)
    S.capsule("ladle-stick", cup + (m - cup).normalized() * 0.058 + Vector((0, 0, 0.012)), m + (m - cup).normalized() * 0.05, 0.009, WOOD_D)
    print("hands", [round(v, 2) for v in h], [round(v, 2) for v in m], level)
    for o in bpy.data.objects:
        if o.name.startswith(("dish", "bowl", "pot-", "ladle", "brush")):
            o.display.show_shadows = False
    return over, level


if __name__ == "__main__":
    os.makedirs(C.OUT, exist_ok=True)
    over, level = build()
    C.SKY = LIGHT
    bpy.context.scene.display.light_direction = Vector((0.25, 0.2, 0.95)).normalized()
    C.shot(NAME, (0.05, -2.8, 1.95), (0.05, 0.1, 0.72), 38)
    seen = {k: v["part_seen"] for k, v in exact.layers(C.OUT, NAME, over, over, bare=over).items()}
    print(seen)
    gap = exact.apart(C.OUT, NAME)
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump({"vessels": 3, "ladles": 1, "depthM": {n: h for n, _, _, h in VESSELS}, "levelM": level, "partSeen": seen, "gapToTheFriends_px": gap, "size_px": [S.W, S.H]}, f, indent=1)
    print("ok:blockout", NAME)
