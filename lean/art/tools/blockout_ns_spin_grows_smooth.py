"""Block-out for the hero of `ns-spin-grows-smooth`: felt strips slide against each other, and the stripes across them get thin and close.

    blender-python lean/art/tools/blockout_ns_spin_grows_smooth.py OUT_DIR
        # OUT_DIR/ns-spin-grows-smooth.png (1600x1000), the exact layer of the felt, and OUT_DIR/counts.json

The felt is a sheet that was sheared: a point at (x, y) has moved by SHIFT * sin(2 pi y) along the table, as in the flow of the theorem. Each
strip is cut from this sheet, so every stripe goes on from strip to strip. Asserted: no gap in a stripe at any of the cuts, and no strip torn.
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

NAME = "ns-spin-grows-smooth"
TOP, STRIPS, BREADTH, LENGTH, SHIFT, STRIPES = 0.42, 10, 1.1, 2.0, 0.3, 20       # table; felt strips; whole breadth; length; largest shift; stripes
MAGENTA, WOOL, WOOL_D, CHAR, CHAR_D, OAK, OAK_D, WALL, WALL_D, FLOOR, FLOOR_D, SKY = (0.82, 0.2, 0.52), (0.94, 0.9, 0.82), (0.8, 0.75, 0.66), (0.34, 0.33, 0.36), (0.28, 0.27, 0.3), (0.66, 0.49, 0.33), (0.48, 0.34, 0.22), (0.9, 0.89, 0.87), (0.83, 0.82, 0.8), (0.72, 0.66, 0.58), (0.67, 0.61, 0.53), (0.93, 0.95, 0.96)


def shift(v):
    """How far the point at the part v of the breadth (0 in front, 1 behind) has moved along the table."""
    return SHIFT * math.sin(2 * math.pi * v)


def felt():
    over, cut = [], 0.0035
    z = TOP + 0.021                                          # the felt lies on the table and does not sink into it
    at = lambda u, v, h=0.0: (LENGTH * (u - 0.5) + shift(v), -BREADTH / 2 + BREADTH * v, z + h)
    for k in range(STRIPS):
        a, b = k / STRIPS + cut, (k + 1) / STRIPS - cut
        vs, fs, mats, m = [], [], [], 6
        n = 2 * STRIPES + 1
        for j in range(m + 1):
            v = a + (b - a) * j / m
            vs += [at(i / n, v) for i in range(n + 1)]
        for j in range(m):
            for i in range(n):
                fs.append((j * (n + 1) + i, j * (n + 1) + i + 1, (j + 1) * (n + 1) + i + 1, (j + 1) * (n + 1) + i))
                mats.append(i % 2)
        me = bpy.data.meshes.new(f"felt{k}")
        me.from_pydata(vs, [], fs)
        me.materials.append(S.mat(WOOL))
        me.materials.append(S.mat(MAGENTA))
        me.polygons.foreach_set("material_index", mats)
        o = bpy.data.objects.new(f"felt{k}", me)
        bpy.context.scene.collection.objects.link(o)
        t = o.modifiers.new("t", "SOLIDIFY")
        t.thickness, t.offset = 0.02, -1
        over.append(f"felt{k}")
    for k in range(1, STRIPS):                               # at each cut the stripe of one strip meets the stripe of the next
        v = k / STRIPS
        assert abs(shift(v + cut) - shift(v - cut)) < 0.45 * LENGTH / (2 * STRIPES + 1), "the stripe goes on across the cut"
    steep = max(abs(shift((k + 1) / STRIPS) - shift(k / STRIPS)) for k in range(STRIPS))
    assert steep > 2 * LENGTH / (2 * STRIPES + 1), "the strips have clearly moved against each other"
    return over


def corner():
    S.box("floor", (0, 1, -0.03), (12, 9, 0.04), FLOOR, bevel=0)
    for k in range(-12, 13):
        S.box(f"floorboard{k}", (0.5 * k, 1, -0.006), (0.485, 9, 0.012), FLOOR if k % 2 else FLOOR_D, bevel=0.004)
    wy = 2.7
    S.box("wall", (0, wy, 1.5), (12, 0.1, 3.2), WALL, bevel=0)
    S.box("wall-low", (0, wy - 0.05, 0.35), (12, 0.05, 0.7), WALL_D, bevel=0)
    S.box("table", (0, 0, TOP - 0.03), (2.9, 1.36, 0.06), OAK, bevel=0.012)
    for x in (-1.33, 1.33):
        for y in (-0.56, 0.56):
            S.box(f"table-leg{x}{y}", (x, y, (TOP - 0.06) / 2), (0.09, 0.09, TOP - 0.06), OAK_D, bevel=0.008)
    S.box("rack", (1.55, wy - 0.25, 0.62), (1.5, 0.32, 0.05), OAK)
    for x in (0.87, 2.23):
        S.box(f"rack-leg{x}", (x, wy - 0.25, 0.3), (0.07, 0.28, 0.6), OAK_D)
    for k, (x, z, c) in enumerate(((1.05, 0.74, WOOL), (1.33, 0.74, CHAR), (1.61, 0.74, WOOL_D), (1.19, 0.96, CHAR_D), (1.47, 0.96, WOOL))):       # rolls of plain felt
        S.cyl(f"roll{k}", (x, wy - 0.27, z + 0.01), 0.125, 0.34, c).rotation_euler = (math.radians(90), 0, 0)
    C.basket("basket", -1.95, 1.6, 0.0, 0.22, 0.26)
    for k in range(6):
        S.sphere(f"wool{k}", (-1.95 + 0.1 * math.cos(k), 1.6 + 0.1 * math.sin(k), 0.29 + 0.03 * (k % 2)), (0.09, 0.09, 0.07), WOOL if k % 2 else WOOL_D)


def world(name):
    bpy.context.view_layer.update()
    return bpy.data.objects[name].matrix_world.translation.copy()


def build():
    C.start(False)
    corner()
    over = felt()
    # Tlatoāni behind the table pulls the striped scarf long between both hands
    C.tla((-0.45, 1.12, 0), 1.3, facing=0, aim_r=(78, 34, 0), aim_l=(78, 34, 0), tail=62)
    body = bpy.data.objects["tla-body"]
    bpy.ops.mesh.primitive_cone_add(vertices=48, radius1=0.285, radius2=0.14, depth=0.56)
    o = S._finish(bpy.context.active_object, "tla-coat", WOOL_D)
    o.parent, o.location, o.scale = body, (0, 0.0, 0.46), (1, 0.87, 1)
    for k in range(5):                                       # thin magenta stripes round the coat
        t = (k + 0.7) / 5.6
        o = C.torus(f"tla-coatstripe{k}", (0, 0, 0.18 + 0.56 * t), 0.287 - 0.145 * t, 0.006, MAGENTA)
        o.parent, o.scale = body, (1, 0.87, 1)
    for o in list(bpy.data.objects):
        if o.name.startswith(("tla-step", "tla-hem2")):
            bpy.data.objects.remove(o, do_unlink=True)
    a, b = world("tla-hand-1"), world("tla-hand1")
    n, w = 25, 0.085
    p = lambda t, s: a + (b - a) * t + Vector((0, -0.05, -0.05 * math.sin(math.pi * t) + s * w / 2))
    me = bpy.data.meshes.new("scarf")
    me.from_pydata([p(-0.06 + 1.12 * i / n, s) for i in range(n + 1) for s in (-1, 1)], [], [(2 * i, 2 * i + 2, 2 * i + 3, 2 * i + 1) for i in range(n)])
    me.materials.append(S.mat(WOOL))
    me.materials.append(S.mat(MAGENTA))
    me.polygons.foreach_set("material_index", [i % 2 for i in range(n)])
    o = bpy.data.objects.new("scarf", me)
    bpy.context.scene.collection.objects.link(o)
    t = o.modifiers.new("t", "SOLIDIFY")
    t.thickness = 0.012
    # Mācron at the right end of the table pushes the strip that has moved least far to the right
    v = 7.5 / STRIPS
    end = Vector((LENGTH / 2 + shift(v), -BREADTH / 2 + BREADTH * v, TOP + 0.014))
    C.mac((end.x + 0.42, end.y + 0.02, TOP), 0.5, facing=-78, aim_r=(64, 0, 10), aim_l=(64, 0, 10), mood="happy")
    h1, h2 = world("mac-hand_r"), world("mac-hand_l")
    m = (h1 + h2) / 2
    S.capsule("pusher-bar", h1 + (h1 - h2) * 0.1, h2 + (h2 - h1) * 0.1, 0.012, OAK_D)     # both hands hold the cross bar
    S.box("pusher", end + Vector((0.025, 0, 0.012)), (0.028, 0.1, 0.05), OAK, bevel=0.005)
    S.capsule("pusher-rod", end + Vector((0.03, 0, 0.02)), m, 0.01, OAK_D)
    for o in bpy.data.objects:
        if o.name.startswith(("felt", "scarf", "pusher", "roll", "wool")):
            o.display.show_shadows = False
    return over


if __name__ == "__main__":
    os.makedirs(C.OUT, exist_ok=True)
    over = build()
    C.SKY = SKY
    bpy.context.scene.display.light_direction = Vector((-0.14, 0.12, 0.98)).normalized()
    C.shot(NAME, (0.05, -2.95, 2.35), (0.08, 0.36, 0.62), 36)
    seen = {k: v["part_seen"] for k, v in exact.layers(C.OUT, NAME, over, over, bare=over).items()}
    print(seen)
    # the strip in front is whole; each other strip loses only its front cut side, which the strip before it hides
    assert seen["felt0"] > 0.97 and min(seen.values()) > 0.75, "nothing hides the felt"
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump({"strips": STRIPS, "stripesAcross": STRIPES, "largestShiftM": SHIFT, "scarves": 1, "pushers": 1, "partSeen": seen, "size_px": [S.W, S.H]}, f, indent=1)
    print("ok:blockout", NAME)
