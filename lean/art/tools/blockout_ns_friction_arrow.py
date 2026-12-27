"""Block-out for the hero of `ns-friction-arrow`: seven equal windsocks, all full, level and pointing the same way.

    blender-python lean/art/tools/blockout_ns_friction_arrow.py OUT_DIR
        # OUT_DIR/ns-friction-arrow.png (1600x1000), the exact layer of the windsocks, and OUT_DIR/counts.json

The picture shows the one flow that is left: the same velocity at every place. So all windsocks are one mesh, moved but not turned or
stretched. Asserted, together with their number and that none of them is hidden; the vane points the same way.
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

NAME = "ns-friction-arrow"
N, X0, STEP, ROW_Y, SOCK_Z, SOCK_L = 7, -1.72, 0.52, 1.1, 1.72, 0.4
UMBER, UMBER_D, CREAM, SAND, SAND_D, GRASS, POLE, SKY, CLOUD, SILVER, SILVER_D = (0.62, 0.38, 0.22), (0.45, 0.29, 0.19), (0.96, 0.91, 0.8), (0.86, 0.77, 0.6), (0.8, 0.7, 0.53), (0.66, 0.66, 0.44), (0.5, 0.37, 0.26), (0.82, 0.89, 0.93), (0.92, 0.94, 0.95), (0.76, 0.78, 0.8), (0.58, 0.61, 0.65)


def sock_mesh():
    """A full windsock along +x: five stripes, wide at the mouth, a little narrower at the end, open at both."""
    n, rings = 36, [(0.0, 0.088), (0.2, 0.086), (0.4, 0.081), (0.6, 0.074), (0.8, 0.066), (1.0, 0.057)]
    vs = [(SOCK_L * t, r * math.cos(2 * math.pi * k / n), r * math.sin(2 * math.pi * k / n)) for t, r in rings for k in range(n)]
    fs = [(i * n + k, i * n + (k + 1) % n, (i + 1) * n + (k + 1) % n, (i + 1) * n + k) for i in range(len(rings) - 1) for k in range(n)]
    me = bpy.data.meshes.new("sock")
    me.from_pydata(vs, [], fs)
    me.materials.append(S.mat(UMBER))
    me.materials.append(S.mat(CREAM))
    me.polygons.foreach_set("material_index", [(i // n) % 2 for i in range(len(fs))])
    return me


def hill():
    S.sphere("hill", (0.2, 1.0, -9.0), (16, 9, 9.0), SAND)
    S.sphere("hill-path", (0.2, 0.15, -9.0), (15, 9, 9.004), SAND_D).scale.y = 0.07
    for k in range(20):
        S.sphere(f"far{k}", (-15 + 1.6 * k, 18 + k % 3, -2.6), (2.2, 1.0, 1.5 + 0.3 * (k % 2)), (0.68, 0.72, 0.62) if k % 2 else (0.62, 0.68, 0.6))
    for k, (x, z, w) in enumerate(((-6, 7.2, 3.2), (-1, 8.3, 4.0), (5, 7.4, 3.4), (9, 8.6, 3.0))):      # high thin cloud
        S.sphere(f"cloud{k}", (x, 24, z), (w, 0.2, 0.16), CLOUD)
        S.sphere(f"cloud-b{k}", (x + 1.4, 24.2, z + 0.3), (0.7 * w, 0.2, 0.12), CLOUD)
    for j, (x, y) in enumerate(((-2.0, 0.3), (-0.35, -0.75), (0.7, 0.55), (1.95, -0.2), (-1.4, -1.0), (1.2, -1.15), (2.4, 0.8), (-2.7, 0.9))):
        for k in range(8):                                   # grass that leans with the same wind, all blades alike
            a, h = 0.05 * (k - 3.5), 0.17 + 0.03 * (k % 3)
            C.tube(f"grass{j}{k}", [(x + a, y, -0.02), (x + a + 0.05, y, 0.7 * h), (x + a + 0.17, y, h)], 0.011, GRASS, [1, 0.8, 0.15])


def world(name):
    bpy.context.view_layer.update()
    return bpy.data.objects[name].matrix_world.translation.copy()


def build():
    C.start(False)
    hill()
    me, socks = sock_mesh(), []
    for k in range(N):
        x = X0 + STEP * k
        S.capsule(f"pole{k}", (x, ROW_Y, -0.1), (x, ROW_Y, SOCK_Z + 0.12), 0.017, POLE)
        S.sphere(f"pole-top{k}", (x, ROW_Y, SOCK_Z + 0.13), (0.026,) * 3, UMBER_D)
        C.torus(f"mouth{k}", (x + 0.035, ROW_Y - 0.0, SOCK_Z), 0.09, 0.008, UMBER_D, rot=(0, 90, 0))
        o = bpy.data.objects.new(f"sock{k}", me)
        bpy.context.scene.collection.objects.link(o)
        o.location = (x + 0.035, ROW_Y, SOCK_Z)
        socks.append(o)
    # Tlatoāni walks along the row in a long coat, a closed film can under one arm
    C.tla((-0.62, 0.05, 0.0), 1.2, facing=34, aim_r=(24, 18, 0), aim_l=(34, 26, 0), tail=30, head_tilt=-3)
    body = bpy.data.objects["tla-body"]
    bpy.ops.mesh.primitive_cone_add(vertices=48, radius1=0.285, radius2=0.14, depth=0.56)
    o = S._finish(bpy.context.active_object, "tla-coat", UMBER_D)
    o.parent, o.location, o.scale = body, (0, 0.0, 0.46), (1, 0.87, 1)
    for o in list(bpy.data.objects):                         # the coat covers the hem of the tunic
        if o.name.startswith(("tla-step", "tla-hem2")):
            bpy.data.objects.remove(o, do_unlink=True)
    for key, a in (("tla-leg_r", 22), ("tla-leg_l", -18)):
        bpy.data.objects[key].rotation_euler.x += math.radians(a)
    h = world("tla-hand1")
    can = h + Vector((-0.02, -0.05, 0.07))
    for name, r, d, c in (("can", 0.155, 0.05, SILVER), ("can-lid", 0.16, 0.018, SILVER_D)):
        o = S.cyl(name, can + Vector((0.0, 0.0, 0)), r, d, c)
        o.rotation_euler = (math.radians(78), 0, math.radians(26))
    # Mācron on a flat stone holds up a small vane: a stiff pennant that turns on a stick
    S.box("stone", (0.98, 0.1, 0.05), (0.42, 0.36, 0.16), (0.68, 0.66, 0.62), bevel=0.03)
    C.mac((0.98, 0.1, 0.13), 0.52, facing=-8, aim_r=(20, 18, 0), aim_l=(112, 40, 0), mood="happy")
    m = world("mac-hand_l")
    top = m + Vector((0.0, -0.01, 0.17))
    S.capsule("vane-stick", m + Vector((0, 0, -0.04)), top, 0.008, POLE)
    S.sphere("vane-ball", top + Vector((0, 0, 0.012)), (0.016,) * 3, UMBER_D)
    C.poly("vane-fin", [top + Vector(v) for v in ((0.012, 0, 0.0), (0.012, 0, -0.1), (0.24, 0, -0.05))], UMBER, 0.006)      # wide at the stick, its point with the wind
    for o in bpy.data.objects:
        if o.name.startswith(("cloud", "far", "grass", "sock", "mouth", "vane", "pole", "can")):
            o.display.show_shadows = False
    bpy.context.view_layer.update()
    turn = {tuple(round(v, 6) for row in o.matrix_world.to_3x3() for v in row) for o in socks}
    assert len(socks) == N == 7 and len(turn) == 1 and len({o.data.name for o in socks}) == 1, "seven windsocks, one shape, one direction"
    assert len({round(o.location.z, 6) for o in socks}) == 1, "all level"
    return socks


if __name__ == "__main__":
    os.makedirs(C.OUT, exist_ok=True)
    socks = build()
    C.SKY = SKY
    bpy.context.scene.display.light_direction = Vector((0.25, 0.3, 0.92)).normalized()
    C.shot(NAME, (0.02, -3.5, 1.35), (0.02, 0.4, 0.93), 37)
    things = [o.name for o in socks]
    over = things + [f"mouth{k}" for k in range(N)]
    seen = {k: v["part_seen"] for k, v in exact.layers(C.OUT, NAME, things, over, bare=over).items()}
    print(seen)
    assert min(seen.values()) > 0.9, "no windsock is hidden"
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump({"windsocks": N, "vanes": 1, "filmCans": 1, "partSeen": seen, "size_px": [S.W, S.H]}, f, indent=1)
    print("ok:blockout", NAME)
