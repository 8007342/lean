"""Block-out for the hero of `ns-plane-frictionless`: a curling stone glides on flat ice and does not come to rest.

    blender-python lean/art/tools/blockout_ns_plane_frictionless.py OUT_DIR
        # OUT_DIR/ns-plane-frictionless.png (1600x1000), the exact layer of the trace, and OUT_DIR/counts.json

The path is one smooth curve (a cubic B-spline). It comes in from outside the picture, the trace ends at the stone, and the path goes on
ahead of the stone until it leaves the picture again. Asserted: the trace is one piece and smooth, its older end lies outside the
picture, the ice ahead of the stone is open up to the edge of the picture, nothing stands on the path, and the ice is flat.
"""
import json
import math
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bpy  # noqa: E402
from bpy_extras.object_utils import world_to_camera_view  # noqa: E402
from mathutils import Vector  # noqa: E402
import blockout_classics as C  # noqa: E402
import exact  # noqa: E402
import scene as S  # noqa: E402

NAME = "ns-plane-frictionless"
KNOTS = [(5.4, 1.5), (4.0, 1.4), (2.6, 1.25), (1.4, 1.32), (0.3, 1.2), (-0.62, 0.72), (-0.5, -0.05), (0.35, -0.38), (1.3, -0.42), (2.3, -0.55), (3.6, -0.85), (5.0, -1.2)]
STONE_AT = 6.05                                              # where the stone is on the path (knot intervals)
POND, RADII = Vector((1.75, 0.15, 0)), (3.05, 1.95)          # the pond: an ellipse that is larger than the picture on the right
R = 0.17                                                     # of a curling stone
ICE, ICE_L, TRACE, SNOW, SNOW_D = (0.72, 0.87, 0.95), (0.8, 0.92, 0.97), (0.98, 0.995, 1.0), (0.95, 0.97, 1.0), (0.84, 0.89, 0.96)
GRANITE, GRANITE_D, TEAL, CREAM = (0.5, 0.52, 0.56), (0.38, 0.4, 0.45), (0.15, 0.5, 0.48), (0.96, 0.92, 0.82)
FIR, FIR_D, BARK, OAK, SKY = (0.3, 0.47, 0.4), (0.24, 0.39, 0.35), (0.42, 0.33, 0.28), (0.62, 0.45, 0.28), (0.8, 0.89, 0.97)


def path(t):
    """The cubic B-spline through the knots' neighbourhood: twice continuously differentiable, so no corner and no gap."""
    i = min(int(t), len(KNOTS) - 4)
    u = t - i
    b = ((1 - u) ** 3 / 6, (3 * u ** 3 - 6 * u * u + 4) / 6, (-3 * u ** 3 + 3 * u * u + 3 * u + 1) / 6, u ** 3 / 6)
    return Vector((sum(w * KNOTS[i + k][0] for k, w in enumerate(b)), sum(w * KNOTS[i + k][1] for k, w in enumerate(b)), 0))


def heading(t):
    return (path(t + 0.01) - path(t - 0.01)).normalized()


def on_ice(p, margin=0.0):
    return ((p.x - POND.x) / (RADII[0] - margin)) ** 2 + ((p.y - POND.y) / (RADII[1] - margin)) ** 2 < 1


def ahead(t, d):
    """The place on the path that lies the distance d ahead of t."""
    p, left = path(t), d
    while left > 0:
        t += 0.005
        q = path(t)
        left -= (q - p).length
        p = q
    return t


def melt(prefix, voxel):
    """Joins the balls whose names start with prefix into one soft shape, so that no outline runs between them."""
    parts = [o for o in bpy.data.objects if o.name.startswith(prefix)]
    bpy.ops.object.select_all(action="DESELECT")
    for o in parts:
        o.select_set(True)
    bpy.context.view_layer.objects.active = parts[0]
    bpy.ops.object.join()
    bpy.ops.object.transform_apply(location=True, rotation=True, scale=True)
    m = parts[0].modifiers.new("remesh", "REMESH")
    m.mode, m.voxel_size, m.use_smooth_shade = "VOXEL", voxel, True
    m = parts[0].modifiers.new("smooth", "SMOOTH")
    m.factor, m.iterations = 0.5, 12


def garden():
    S.box("snow", (0, 3, -0.03), (24, 18, 0.03), SNOW, bevel=0)
    ring = [(POND.x + RADII[0] * math.cos(a), POND.y + RADII[1] * math.sin(a)) for a in (2 * math.pi * k / 96 for k in range(96))]
    C.poly("ice", [(x, y, -0.008) for x, y in ring], ICE)
    rnd = random.Random(7)
    for k in range(90):                                      # a soft bank of snow round the ice
        a = 2 * math.pi * k / 90
        x, y = POND.x + (RADII[0] + 0.14) * math.cos(a), POND.y + (RADII[1] + 0.14) * math.sin(a)
        S.sphere(f"bank{k}", (x, y, -0.02), (0.24 + 0.05 * rnd.random(), 0.2, 0.09 + 0.05 * rnd.random()), SNOW)
    melt("bank", 0.035)
    for k in range(18):                                      # a hedge under snow
        x = -4.6 + 0.55 * k
        S.sphere(f"hedge{k}", (x, 4.3 + 0.15 * (k % 2), 0.4), (0.45, 0.35, 0.55), FIR if k % 2 else FIR_D)
        S.sphere(f"cap{k}", (x, 4.24 + 0.1 * (k % 2), 0.78 + 0.04 * (k % 3)), (0.45, 0.36, 0.2), SNOW)
    melt("cap", 0.05)
    melt("hedge", 0.05)
    for j, (x, y, h) in enumerate(((-2.3, 3.0, 1.5), (0.9, 3.3, 1.2), (3.1, 3.1, 1.6))):       # three small firs with snow
        S.cyl(f"trunk{j}", (x, y, 0.12), 0.07, 0.28, BARK)
        for k in range(3):
            z, r = 0.25 + 0.27 * h * k, 0.52 * h * (1 - 0.27 * k) / 1.5
            bpy.ops.mesh.primitive_cone_add(vertices=40, radius1=r, radius2=0.03, depth=0.42 * h, location=(x, y, z + 0.2 * h))
            S._finish(bpy.context.active_object, f"fir{j}{k}", FIR if k % 2 else FIR_D)
            bpy.ops.mesh.primitive_cone_add(vertices=40, radius1=0.62 * r, radius2=0.02, depth=0.27 * h, location=(x, y, z + 0.29 * h))
            S._finish(bpy.context.active_object, f"firsnow{j}{k}", SNOW)
    for k in range(5):                                       # a low wooden fence on the left
        S.box(f"fence{k}", (-3.4 + 0.42 * k, 2.35, 0.27), (0.1, 0.06, 0.56), OAK, bevel=0.01)
        S.sphere(f"fencecap{k}", (-3.4 + 0.42 * k, 2.35, 0.57), (0.08, 0.07, 0.045), SNOW)
    S.box("fence-rail", (-2.56, 2.32, 0.36), (1.95, 0.04, 0.08), OAK, bevel=0.01)


def curling_stone(name, p, ang):
    """Granite, flat below, with a teal handle along the direction ang (degrees)."""
    a = math.radians(ang)
    S.sphere(name, p + Vector((0, 0, 0.085)), (R, R, 0.085), GRANITE)
    S.cyl(name + "-band", p + Vector((0, 0, 0.085)), R + 0.003, 0.03, GRANITE_D)
    S.cyl(name + "-cap", p + Vector((0, 0, 0.168)), 0.07, 0.02, TEAL)
    u = Vector((math.cos(a), math.sin(a), 0))
    top = p + Vector((0, 0, 0.235))
    C.tube(name + "-handle", [p + Vector((0, 0, 0.17)) - u * 0.03, top - u * 0.035, top + u * 0.09], 0.017, TEAL)
    return top + u * 0.03


def trace():
    """One ribbon of scraped ice from outside the picture up to the stone."""
    n, w, vs = 400, 0.028, []
    for i in range(n + 1):
        t = STONE_AT * i / n
        p, u = path(t), heading(max(t, 0.02))
        s = Vector((-u.y, u.x, 0))
        vs += [p + s * w + Vector((0, 0, 0.001)), p - s * w + Vector((0, 0, 0.001))]
    me = bpy.data.meshes.new("trace")
    me.from_pydata(vs, [], [(2 * i, 2 * i + 1, 2 * i + 3, 2 * i + 2) for i in range(n)])
    o = bpy.data.objects.new("trace", me)
    bpy.context.scene.collection.objects.link(o)
    o.data.materials.append(S.mat(TRACE))
    pts = [path(STONE_AT * i / n) for i in range(n + 1)]
    assert max((q - p).length for p, q in zip(pts, pts[1:])) < 0.05, "one piece, without a gap"
    turn = [heading(STONE_AT * (i + 1) / n).angle(heading(STONE_AT * i / n)) for i in range(4, n - 1)]
    assert max(turn) < math.radians(4), "smooth: it may turn sharply, but it has no corner"
    return pts


def scarf():
    """A long knitted scarf in cream and teal."""
    body = bpy.data.objects["tla-body"]
    def put(o, loc, rot=(0, 0, 0)):
        o.parent, o.location, o.rotation_euler = body, loc, [math.radians(a) for a in rot]
    for k in range(2):
        put(C.torus(f"tla-scarf{k}", (0, 0, 0), 0.155 + 0.012 * k, 0.042, TEAL if k else CREAM), (0, -0.03, 0.735 - 0.055 * k), (8, 0, 0))
    for k in range(7):                                       # the hanging end, striped
        put(S.box(f"tla-end{k}", (0, 0, 0), (0.115, 0.035, 0.062), CREAM if k % 2 else TEAL, bevel=0.008), (0.1 + 0.004 * k, -0.2 - 0.008 * k, 0.655 - 0.06 * k), (-8, 0, 0))


def world(name):
    bpy.context.view_layer.update()
    return bpy.data.objects[name].matrix_world.translation.copy()


def build():
    C.start(False)
    garden()
    pts = trace()
    p, u = path(STONE_AT), heading(STONE_AT)
    curling_stone("stone", p, math.degrees(math.atan2(u.y, u.x)))
    # Tlatoāni on the bank at the left, a second stone in the hand
    C.tla((-1.42, 0.92, 0.03), 1.15, facing=42, aim_r=(30, 20, 0), aim_l=(56, 10, 6), tail=42, head_tilt=-4)
    scarf()
    h = world("tla-hand-1")
    curling_stone("second", Vector((h.x, h.y - 0.02, h.z - 0.27)), 10)
    # Mācron beside the path, ahead of the stone; the brush sweeps the ice right before it
    t = ahead(STONE_AT, 0.42)
    b, v = path(t), heading(t)
    t2 = ahead(STONE_AT, 0.86)
    m = path(t2) + Vector((-heading(t2).y, heading(t2).x, 0)) * 0.27
    face = math.degrees(math.atan2(b.x - m.x, -(b.y - m.y)))
    C.mac(m, 0.46, facing=face + 14, aim_r=(64, 0, 10), aim_l=(30, 24, 0), mood="happy")
    hand = world("mac-hand_r")
    S.capsule("brush-rod", b + Vector((0, 0, 0.05)), hand + (hand - b).normalized() * 0.12, 0.011, OAK)
    S.box("brush-head", b + Vector((0, 0, 0.045)), (0.07, 0.2, 0.03), OAK, rot=(0, 0, math.degrees(math.atan2(v.y, v.x))), bevel=0.006)
    S.box("brush-hair", b + Vector((0, 0, 0.016)), (0.06, 0.19, 0.03), CREAM, rot=(0, 0, math.degrees(math.atan2(v.y, v.x))), bevel=0.003)
    return pts, m


def measure(pts, mac):
    sc, cam = bpy.context.scene, bpy.context.scene.camera
    deps, o = bpy.context.evaluated_depsgraph_get(), cam.matrix_world.translation

    def view(p):
        v = world_to_camera_view(sc, cam, p)
        return v.x, v.y

    inside = lambda p: 0 <= view(p)[0] <= 1 and 0 <= view(p)[1] <= 1
    px = lambda p: [round(view(p)[0] * S.W), round((1 - view(p)[1]) * S.H)]
    assert not inside(pts[0]) and inside(pts[-1]), "the older end of the trace is outside the picture, the stone is in it"
    assert all(on_ice(p, 0.1) for p in pts if inside(p)), "the trace lies on the ice"
    flips = sum(inside(a) != inside(b) for a, b in zip(pts, pts[1:]))
    assert flips == 1, "the trace crosses the edge of the picture once"
    t, free = STONE_AT, []
    while inside(path(t)):
        t += 0.01
        free.append(path(t))
        assert t < len(KNOTS) - 3, "the path leaves the picture"
    assert all(on_ice(p, 0.1) for p in free), "open ice ahead of the stone up to the edge of the picture"
    assert min((p - mac).length for p in free) > 0.2, "nobody stands on the path"
    seen = 0
    look = [p for p in pts if inside(p) and (p - pts[-1]).length > R + 0.03]
    for p in look:
        hit, _, _, _, ob, _ = sc.ray_cast(deps, o, (p + Vector((0, 0, 0.001)) - o).normalized())
        seen += bool(hit and ob.name == "trace")
    print("trace points in the picture", len(look), "seen", seen)
    assert seen > 0.9 * len(look), "the trace is not hidden"
    return {"traces": 1, "movingStones": 1, "stonesInTheHand": 1, "brushes": 1, "traceSeen": round(seen / len(look), 3), "freePathAheadM": round(sum((q - p).length for p, q in zip(free, free[1:])), 2),
            "px": {"stone": px(pts[-1]), "pathLeavesAt": px(free[-1]), "traceEntersAt": px(next(p for p in pts if inside(p)))}, "size_px": [S.W, S.H]}


if __name__ == "__main__":
    os.makedirs(C.OUT, exist_ok=True)
    pts, m = build()
    C.SKY = SKY
    bpy.context.scene.display.light_direction = Vector((-0.35, 0.3, 0.88)).normalized()     # clear morning light
    C.shot(NAME, (0.1, -3.55, 2.75), (0.02, 0.62, 0.38), 37)
    got = measure(pts, m)
    got["partSeen"] = {k: v["part_seen"] for k, v in exact.layers(C.OUT, NAME, ["trace"], ["trace"], bare=["trace"]).items()}
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump(got, f, indent=1)
    print("ok:blockout", NAME)
