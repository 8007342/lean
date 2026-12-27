"""Block-out for the hero of `ns-space-short-time`: one ribbon of dye in a deep tank, and a sandglass that is half run.

    blender-python lean/art/tools/blockout_ns_space_short_time.py OUT_DIR
        # OUT_DIR/ns-space-short-time.png (1600x1000), the exact layers of ribbon and sand, and OUT_DIR/counts.json

Glass is drawn open towards the camera (Workbench has no clear glass here): the tank has a back, a floor, two sides and an edge frame, the
sandglass has the back half of its wall. Asserted: the ribbon is one piece and smooth, lies in the water, and does not cross or
touch itself in the picture (so nobody sees a knot); the sand above and the sand below have the same volume; the tank is deep.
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
import blockout_ns_plane_global as P  # noqa: E402  (the same workshop)
import exact  # noqa: E402
import scene as S  # noqa: E402

NAME = "ns-space-short-time"
TOP = 0.5                                                    # of the bench
TANK, HX, HY, HZ, LEVEL = Vector((0.3, 0.0, TOP + 0.02)), 0.56, 0.3, 0.86, 0.79     # foot, half sides, height, water level
GR, GH, NECK, FILL = 0.088, 0.145, 0.009, 0.7                   # sandglass: radius, height of one bulb, neck, part of a bulb that all sand fills
WATER, WATER_D, WATER_L, EDGE, PALE = (0.66, 0.86, 0.9), (0.57, 0.79, 0.85), (0.85, 0.95, 0.97), (0.42, 0.62, 0.68), (0.86, 0.93, 0.94)
AMBER, SAND, OAK, OAK_D, BRASS, MORNING = (0.93, 0.56, 0.1), (0.9, 0.74, 0.45), (0.6, 0.42, 0.26), (0.44, 0.29, 0.17), (0.72, 0.55, 0.25), (0.84, 0.94, 0.98)


def ribbon_points(n=600):
    """A curve given by its heading: a sway that goes over into one open curl. Smooth, because the heading is continuous with its slope."""
    pts, x, z, th, ds = [], 0.0, 0.0, math.radians(-115), 2.1 / n
    for i in range(n + 1):
        s = i * ds
        pts.append((x, z))
        sway = 5.2 * math.cos(2 * math.pi * s / 0.62) if s < 0.93 else 0.0
        t = min(max((s - 0.93) / 0.25, 0), 1)
        curl = -(t * t * (3 - 2 * t)) * (2.6 + 3.2 * max(0.0, s - 0.93))
        th += (sway * (1 - t) + curl) * ds
        x, z = x + math.cos(th) * ds, z + math.sin(th) * ds
    xs, zs = [p[0] for p in pts], [p[1] for p in pts]
    k = min(0.86 / (max(xs) - min(xs)), 0.69 / (max(zs) - min(zs)))
    cx = (max(xs) + min(xs)) / 2
    out = []
    for i, (a, b) in enumerate(pts):
        y = 0.1 * math.sin(math.pi * i / n * 1.5) - 0.03       # it also goes to the front and to the back: space has a third direction
        out.append(TANK + Vector((k * (a - cx), y, LEVEL - 0.015 + k * (b - max(zs)))))
    return out


def tank():
    x, y, z = TANK
    S.box("tank-floor", (x, y, z), (2 * HX, 2 * HY, 0.02), WATER_D, bevel=0)
    S.box("tank-back", (x, y + HY, z + LEVEL / 2), (2 * HX, 0.012, LEVEL), WATER, bevel=0)
    S.box("tank-back-dry", (x, y + HY, z + (LEVEL + HZ) / 2), (2 * HX, 0.012, HZ - LEVEL), PALE, bevel=0)
    for s in (-1, 1):
        S.box(f"tank-side{s}", (x + s * HX, y, z + LEVEL / 2), (0.012, 2 * HY, LEVEL), WATER_D, bevel=0)
        S.box(f"tank-side-dry{s}", (x + s * HX, y, z + (LEVEL + HZ) / 2), (0.012, 2 * HY, HZ - LEVEL), PALE, bevel=0)
        S.box(f"water-line-side{s}", (x + s * (HX - 0.008), y, z + LEVEL), (0.006, 2 * HY, 0.012), WATER_L, bevel=0)
        for t in (-1, 1):
            S.box(f"tank-post{s}{t}", (x + s * HX, y + t * HY, z + HZ / 2), (0.022, 0.022, HZ), BRASS, bevel=0.004)
    S.box("water-line", (x, y + HY - 0.008, z + LEVEL), (2 * HX, 0.006, 0.012), WATER_L, bevel=0)
    S.box("water-line-front", (x, y - HY, z + LEVEL), (2 * HX, 0.004, 0.006), WATER_L, bevel=0)
    for h in (0.0, HZ):
        for t in (-1, 1):
            S.box(f"tank-long{h}{t}", (x, y + t * HY, z + h), (2 * HX + 0.022, 0.022, 0.022), BRASS, bevel=0.004)
            S.box(f"tank-short{h}{t}", (x + t * HX, y, z + h), (0.022, 2 * HY, 0.022), BRASS, bevel=0.004)


def bulb(h):
    """Radius of the glass at the height h above (or below) the neck."""
    t = min(h / (0.62 * GH), 1.0)
    return NECK + (GR - NECK) * (0.5 - 0.5 * math.cos(math.pi * t)) ** 0.8


def lathe(name, prof, color, half=False):
    """prof: (radius, z) pairs in world height; half: only the wall behind."""
    n = 40
    m = n // 2 + 1 if half else n
    vs = [(r * math.cos(2 * math.pi * k / n), r * math.sin(2 * math.pi * k / n), z) for r, z in prof for k in range(m)]
    fs = [(i * m + k, i * m + (k + 1) % m, (i + 1) * m + (k + 1) % m, (i + 1) * m + k) for i in range(len(prof) - 1) for k in range(m - 1 if half else m)]
    if not half:
        fs += [list(range(m))[::-1], [(len(prof) - 1) * m + k for k in range(m)]]
    me = bpy.data.meshes.new(name)
    me.from_pydata(vs, [], fs)
    o = bpy.data.objects.new(name, me)
    bpy.context.scene.collection.objects.link(o)
    o.data.materials.append(S.mat(color))
    return o


def sandglass(x, y):
    z0 = TOP + 0.02
    mid, d = z0 + GH, GH / 200
    vol = lambda a, b: sum(math.pi * max(bulb((i + 0.5) * d) - 0.006, 0.002) ** 2 * d for i in range(200) if a <= (i + 0.5) * d < b)
    part = FILL * vol(0, GH) / 2                             # half of all sand is above, half below
    up = next(i * d for i in range(201) if vol(0, i * d) >= part)
    low = next(i * d for i in range(201) if vol(GH - i * d, GH) >= part)
    assert abs(vol(0, up) - vol(GH - low, GH)) < 0.03 * part, "as much sand above as below"
    steps = lambda a, b: [a + (b - a) * i / 24 for i in range(25)]
    parts = [lathe("glass-wall", [(bulb(abs(h)) + 0.002, mid + h) for h in [GH * (i / 40 - 1) for i in range(81)]], PALE, half=True),
             lathe("sand-up", [(max(bulb(h) - 0.006, 0.003), mid + h) for h in steps(0.0, up)], SAND),
             lathe("sand-down", [(max(bulb(h) - 0.006, 0.003), mid - h) for h in steps(GH, GH - low)], SAND)]
    for o in parts:
        o.location = (x, y, 0)
    S.cyl("sand-stream", (x, y, mid - (GH - low) / 2), 0.004, GH - low, SAND)
    for k, z in enumerate((z0 - 0.01, mid + GH + 0.01)):
        S.cyl(f"glass-plate{k}", (x, y, z), GR + 0.035, 0.022, OAK)
    for k in range(3):                                       # three posts, none in front of the sand
        a = math.radians((0, 90, 180)[k])
        S.cyl(f"glass-post{k}", (x + (GR + 0.02) * math.cos(a), y + (GR + 0.02) * math.sin(a), mid), 0.009, 2 * GH, OAK_D)
    return Vector((x, y, mid + GH + 0.02)), round(up / GH, 3)


def world(name):
    bpy.context.view_layer.update()
    return bpy.data.objects[name].matrix_world.translation.copy()


def spectacles():
    head = bpy.data.objects["tla-head"]
    def put(o):
        o.parent = head
        return o
    for s in (-1, 1):
        put(C.torus(f"tla-lens{s}", (s * 0.15, -0.318, 0.02), 0.082, 0.007, BRASS, rot=(90, 0, s * 14)))
        put(C.tube(f"tla-cord{s}", [(s * 0.232, -0.295, 0.02), (s * 0.33, -0.17, -0.02), (s * 0.3, -0.12, -0.17), (s * 0.16, -0.14, -0.27)], 0.006, OAK_D))
    put(C.tube("tla-bridge", [(-0.07, -0.325, 0.03), (0, -0.335, 0.045), (0.07, -0.325, 0.03)], 0.007, BRASS))


def build():
    C.start(False)
    P.EVENING = MORNING
    P.room()
    S.bench(TOP, (2.9, 0.9), y=0.02)
    tank()
    pts = ribbon_points()
    n = len(pts)
    C.tube("ribbon", pts[::5], 0.019, AMBER, [0.35 + 0.65 * min(1, i / 12) * (1 if i < 0.7 * n / 5 else max(0.12, 1 - (i - 0.7 * n / 5) / (0.34 * n / 5))) for i in range(len(pts[::5]))])
    # Tlatoāni behind the bench looks at the sand; one hand rests on the sandglass that it has just turned
    C.tla((-1.12, 0.62, 0), 1.3, facing=20, aim_r=(20, 10, 0), aim_l=(118, 34, 0), tail=-50, head_tilt=6)
    spectacles()
    h = world("tla-hand1")
    top, up = sandglass(h.x + 0.02, h.y - 0.04)
    print("hand", [round(v, 3) for v in h], "top of the sandglass", round(top.z, 3))
    # Mācron on a box at the right has stepped back from the tank, the empty dropper in one hand
    S.box("stand", (1.24, 0.0, TOP + 0.1), (0.34, 0.34, 0.2), OAK, bevel=0.012)
    C.mac((1.25, -0.02, TOP + 0.2), 0.46, facing=-28, aim_r=(92, 6, 0), aim_l=(20, 20, 0), mood="curious")
    d = world("mac-hand_r")
    S.capsule("dropper-glass", d + Vector((-0.012, -0.01, 0.02)), d + Vector((-0.03, -0.02, -0.12)), 0.012, PALE)
    S.sphere("dropper-ball", d + Vector((-0.008, -0.008, 0.055)), (0.024, 0.024, 0.036), C.TEAL)
    for o in bpy.data.objects:                               # the shadow of the ribbon on the glass would be a second ribbon
        if o.name.startswith(("ribbon", "tank-", "water-line", "glass-wall")):
            o.display.show_shadows = False
    return pts, h, top, up


def measure(pts, hand, top, up):
    sc, cam = bpy.context.scene, bpy.context.scene.camera
    deps, o = bpy.context.evaluated_depsgraph_get(), cam.matrix_world.translation

    def px(p):
        v = world_to_camera_view(sc, cam, p)
        return v.x * S.W, (1 - v.y) * S.H

    ds = [(q - p).length for p, q in zip(pts, pts[1:])]
    assert max(ds) < 0.02, "one piece, without a gap"
    turn = [(b - a).angle(c - b) for a, b, c in zip(pts, pts[1:], pts[2:])]
    assert max(turn) < math.radians(4), "smooth, without a corner"
    for p in pts:
        q = p - TANK
        assert abs(q.x) < HX - 0.03 and abs(q.y) < HY - 0.03 and 0.03 < q.z < LEVEL, "the ribbon is in the water"
    q = [px(p) for p in pts[::4]]
    gap = min(math.dist(q[i], q[j]) for i in range(len(q)) for j in range(i + 1, len(q)) if sum(ds[4 * i:4 * j]) > 0.16)
    print("smallest distance of the ribbon from itself", round(gap), "px; hand above the sandglass by", round(hand.z - top.z, 3), "m; sand level above", up)
    assert gap > 45, "it never crosses or touches itself in the picture: no knot"
    assert LEVEL > 2 * HY, "a deep tank: deeper than it is wide from front to back"
    assert 0 < hand.z - top.z < 0.07, "the hand rests on the sandglass"
    hit = [sc.ray_cast(deps, o, (p - o).normalized()) for p in pts[::4]]
    seen = sum(bool(h[0] and h[4].name == "ribbon") for h in hit) / len(hit)
    return {"tanks": 1, "ribbons": 1, "sandglasses": 1, "sandAbove": 0.5, "ribbonSeen": round(seen, 3), "ribbonToItselfPx": round(gap), "size_px": [S.W, S.H]}


if __name__ == "__main__":
    os.makedirs(C.OUT, exist_ok=True)
    facts = build()
    bpy.context.scene.display.light_direction = Vector((0.4, 0.15, 0.9)).normalized()       # clear morning light
    C.shot(NAME, (-0.04, -3.6, 1.42), (-0.04, 0.1, 0.9), 41)
    got = measure(*facts)
    things = ["ribbon", "sand-up", "sand-down"]
    got["partSeen"] = {k: v["part_seen"] for k, v in exact.layers(C.OUT, NAME, things, things + ["sand-stream"], bare=things + ["sand-stream"]).items()}
    assert min(got["partSeen"].values()) > 0.7, "nothing hides the ribbon or the sand"
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump(got, f, indent=1)
    print("ok:blockout", NAME)
