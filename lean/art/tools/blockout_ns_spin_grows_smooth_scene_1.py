"""Block-out for scene 1 of `ns-spin-grows-smooth`: the same felt on three small tables: strips even, moved a little, moved much.

    blender-python lean/art/tools/blockout_ns_spin_grows_smooth_scene_1.py OUT_DIR

The strips move by t sin(2 pi v), as in the formula of the page, at three times t. Asserted: every strip has the same length on all tables;
a stripe is as wide as before along the strip, but thinner across itself, and thinnest on the third table.
"""
import json
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bpy  # noqa: E402
from mathutils import Vector  # noqa: E402
import blockout_classics as C  # noqa: E402
import blockout_ns_spin_grows_smooth as H  # noqa: E402  (the hero: its corner and colours)
import courtyard as Y  # noqa: E402
import exact  # noqa: E402
import scene as S  # noqa: E402

NAME = "ns-spin-grows-smooth-scene-1"
TOP, STRIPS, STRIPES, LENGTH, BREADTH, FY = 0.42, 10, 8, 0.56, 0.84, -0.12        # height; strips; stripes; size of the felt; its middle
TABLES, MOVES, HALF = (-1.06, 0.02, 1.1), (0.0, 0.055, 0.175), 0.5                 # places; the largest move of a strip; half a table


def felt(j, x, move):
    cut, names = 0.004, []
    at = lambda u, v: (x + LENGTH * (u - 0.5) + move * math.sin(2 * math.pi * v), FY - BREADTH / 2 + BREADTH * v, TOP + 0.021)
    n, m = 2 * STRIPES + 1, 6
    for k in range(STRIPS):
        a, b = k / STRIPS + cut, (k + 1) / STRIPS - cut
        vs = [at(i / n, a + (b - a) * q / m) for q in range(m + 1) for i in range(n + 1)]
        me = bpy.data.meshes.new(f"felt{j}{k}")
        me.from_pydata(vs, [], [(q * (n + 1) + i, q * (n + 1) + i + 1, (q + 1) * (n + 1) + i + 1, (q + 1) * (n + 1) + i) for q in range(m) for i in range(n)])
        me.materials.append(S.mat(H.WOOL))
        me.materials.append(S.mat(H.MAGENTA))
        me.polygons.foreach_set("material_index", [i % 2 for _ in range(m) for i in range(n)])
        o = bpy.data.objects.new(f"felt{j}{k}", me)
        bpy.context.scene.collection.objects.link(o)
        t = o.modifiers.new("t", "SOLIDIFY")
        t.thickness, t.offset = 0.02, -1
        for q in range(m + 1):
            assert abs(vs[q * (n + 1) + n][0] - vs[q * (n + 1)][0] - LENGTH) < 1e-6, "the same length on every table"
        names.append(o.name)
    slope = 2 * math.pi * move / BREADTH                      # the steepest place of a stripe
    return names, LENGTH / n / math.sqrt(1 + slope ** 2)


def build():
    C.start(False)
    H.corner()
    for o in list(bpy.data.objects):
        if o.name.startswith("table"):
            bpy.data.objects.remove(o, do_unlink=True)
    over, thin = [], []
    for j, (x, move) in enumerate(zip(TABLES, MOVES)):
        S.box(f"table{j}", (x, 0.08, TOP - 0.03), (2 * HALF, 1.36, 0.06), H.OAK, bevel=0.012)
        for sx in (-1, 1):
            for y in (-0.52, 0.68):
                S.box(f"table-leg{j}{sx}{y}", (x + sx * (HALF - 0.07), y, (TOP - 0.06) / 2), (0.07, 0.07, TOP - 0.06), H.OAK_D, bevel=0.008)
        names, width = felt(j, x, move)
        over += names
        thin.append(round(width, 4))
        assert LENGTH / 2 + move < HALF - 0.02, "the felt lies on the table"
    assert thin[0] > thin[1] > thin[2] and thin[2] < 0.65 * thin[0], "thinnest on the third table"
    C.tla((-0.5, 1.85, 0), 1.18, facing=8, aim_r=(20, 12, 0), aim_l=(20, 12, 0), tail=60)
    Y.tail_out(-1, 1.4)
    body = bpy.data.objects["tla-body"]
    bpy.ops.mesh.primitive_cone_add(vertices=48, radius1=0.285, radius2=0.14, depth=0.56)
    o = S._finish(bpy.context.active_object, "tla-coat", H.WOOL_D)
    o.parent, o.location, o.scale = body, (0, 0.0, 0.46), (1, 0.87, 1)
    for k in range(5):
        t = (k + 0.7) / 5.6
        o = C.torus(f"tla-coatstripe{k}", (0, 0, 0.18 + 0.56 * t), 0.287 - 0.145 * t, 0.006, H.MAGENTA)
        o.parent, o.scale = body, (1, 0.87, 1)
    for o in list(bpy.data.objects):
        if o.name.startswith(("tla-step", "tla-hem2")):
            bpy.data.objects.remove(o, do_unlink=True)
    C.mac((1.42, 0.66, TOP), 0.52, facing=-22, aim_r=(20, 16, 0), aim_l=(20, 16, 0), mood="happy")
    for o in bpy.data.objects:
        if o.name.startswith(("felt", "roll", "wool")):
            o.display.show_shadows = False
    print("stripe across itself", thin)
    return over, thin


if __name__ == "__main__":
    S.W, S.H = 1200, 750
    os.makedirs(C.OUT, exist_ok=True)
    over, thin = build()
    C.SKY = H.SKY
    bpy.context.scene.display.light_direction = Vector((-0.1, 0.12, 0.98)).normalized()
    C.shot(NAME, (0.02, -2.95, 2.5), (0.02, 0.3, 0.58), 36)
    seen = {k: v["part_seen"] for k, v in exact.layers(C.OUT, NAME, over, over, bare=over).items()}
    print(min(seen.values()))
    assert min(seen.values()) > 0.7, "nothing hides the felt"
    gap = exact.apart(C.OUT, NAME)
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump({"tables": 3, "stripsOnEach": STRIPS, "stripesAcross": STRIPES, "largestMoveM": MOVES, "thinnestStripeM": thin, "smallestPartSeen": min(seen.values()), "gapToTheFriends_px": gap, "size_px": [S.W, S.H]}, f, indent=1)
    print("ok:blockout", NAME)
