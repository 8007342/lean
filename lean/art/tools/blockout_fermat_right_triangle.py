"""Block-out for the hero of `fermat-right-triangle`: five wooden right triangles, one slate tile, one try square.

    blender-python lean/art/tools/blockout_fermat_right_triangle.py OUT_DIR
        # OUT_DIR/fermat-right-triangle.png (1600x1000) and OUT_DIR/counts.json

The sides are those of lean/LeanBoard/Vacuity/Triangles.lean, all drawn with ONE scale (U metres for one unit).
Every triangle lies flat with its short leg along the front of the bench and its right angle at the front right.
Sides, right angles, areas, order, shapes and counts are asserted on the built meshes, not only on the list. Rays
from the camera then check that every corner of every triangle can be seen.
"""
import json
import math
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bpy  # noqa: E402
from bpy_extras.object_utils import world_to_camera_view  # noqa: E402
from mathutils import Matrix, Vector  # noqa: E402
import blockout_classics as C  # noqa: E402
import figures as F  # noqa: E402
import scene as S  # noqa: E402

NAME = "fermat-right-triangle"
SIDES = [(20, 21, 29), (7, 24, 25), (8, 15, 17), (5, 12, 13), (3, 4, 5)]     # (short leg, long leg, hypotenuse)
AREAS = [210, 84, 60, 30, 6]
TILE = 14                      # a whole side: 14 * 14 = 196 < 210 < 225 = 15 * 15, so no whole tile has the area 210
U = 0.036                      # metres for one unit: the only scale in this file
TILT = math.radians(20)          # the tile leans to the camera, so that it reads as a square
GAP, THICK, TOP, FRONT, LEFT = 0.072, 0.024, 0.48, -0.44, -1.03

MAPLE, OAK, OAK_D, FLOOR, PLANK, PLANK_D = (0.95, 0.8, 0.54), (0.42, 0.26, 0.15), (0.3, 0.18, 0.1), (0.7, 0.54, 0.36), (0.76, 0.62, 0.44), (0.68, 0.54, 0.37)
STEEL_D = (0.5, 0.57, 0.63)     # the blade under the smallest: darker, so that it is not read as wood
SLATE, STEEL, BRASS, APRON, APRON_D, CURL = (0.3, 0.37, 0.43), (0.78, 0.82, 0.84), (0.85, 0.68, 0.3), (0.55, 0.33, 0.18), (0.42, 0.24, 0.13), (0.98, 0.9, 0.72)
MORNING, HEDGE, LINEN = (1.0, 0.93, 0.72), (0.6, 0.76, 0.5), (0.9, 0.85, 0.74)


# ---------------------------------------------------------------- the exact part
def check_numbers():
    for a, b, c in SIDES:
        assert a * a + b * b == c * c, "a right angle"
    areas = [a * b // 2 for a, b, _ in SIDES]
    assert areas == AREAS and all(q < p for p, q in zip(areas, areas[1:])), "the areas fall"
    assert all(math.isqrt(s) ** 2 != s for s in areas), "no area is a square"
    assert len({(a / math.gcd(a, b), b / math.gcd(a, b)) for a, b, _ in SIDES}) == 5, "five different shapes"
    assert TILE ** 2 < AREAS[0] < (TILE + 1) ** 2, "the tile just misses"


def triangle(i, x):
    """A flat wooden triangle whose front leg starts at x; returns its three top corners: left, right angle, far."""
    a, b, _ = SIDES[i]
    base = [(x, FRONT), (x + a * U, FRONT), (x + a * U, FRONT + b * U)]
    v = [(px, py, TOP + z) for z in (0, THICK) for px, py in base]
    me = bpy.data.meshes.new(f"tri{i}")
    me.from_pydata(v, [], [(2, 1, 0), (3, 4, 5), (0, 1, 4, 3), (1, 2, 5, 4), (2, 0, 3, 5)])
    o = bpy.data.objects.new(f"tri{i}", me)
    bpy.context.scene.collection.objects.link(o)
    o.data.materials.append(S.mat(MAPLE))
    return [Vector(p) for p in v[3:]]


def check_meshes(tops):
    """Measures the meshes again: sides, right angle and area, all with the one scale U."""
    assert len([o for o in bpy.data.objects if o.name.startswith("tri")]) == 5, "exactly five triangles"
    for i, (a, b, c) in enumerate(SIDES):
        p, q, r = [bpy.data.objects[f"tri{i}"].matrix_world @ v.co for v in bpy.data.objects[f"tri{i}"].data.vertices][3:]
        near = lambda x, y: abs(x - y) < 1e-4
        assert near((q - p).length / U, a) and near((r - q).length / U, b) and near((r - p).length / U, c), "the sides"
        assert abs((p - q).dot(r - q)) < 1e-7, "the right angle"
        assert abs((p - q).cross(r - q).length / 2 / U ** 2 - AREAS[i]) < 1e-3, "the area"
    assert all(tops[i][1].x + 0.9 * GAP < tops[i + 1][0].x for i in range(4)), "a row with clear gaps"


# ---------------------------------------------------------------- the room: old workshop, morning, no other triangle or square
def room():
    S.box("floor", (0, 1.0, -0.02), (9, 7, 0.02), FLOOR, bevel=0)
    for k in range(-10, 11):
        S.box(f"floorgap{k}", (k * 0.36, 1.0, -0.008), (0.014, 7, 0.006), PLANK_D, bevel=0)
    wy = 1.5
    for k in range(-9, 10):                                 # upright wall planks
        S.box(f"plank{k}", (k * 0.31, wy, 1.4), (0.3, 0.05, 2.8), PLANK if k % 2 else PLANK_D, bevel=0.008)
    S.box("wainscot", (0, wy - 0.04, 0.07), (6, 0.04, 0.16), OAK, bevel=0.01)
    # a low side bench along the wall: plants, a jar of chisels, a mallet, a coil of rope, a glue pot
    sx, sy, sz = 1.02, 1.2, 0.34
    S.box("side-bench", (sx, sy, sz - 0.03), (1.62, 0.44, 0.06), C.BLOCK_D)
    for x in (0.28, 1.0, 1.75):
        S.box(f"side-leg{x}", (x, sy - 0.16, (sz - 0.06) / 2), (0.08, 0.08, sz - 0.06), OAK)
    S.box("window-frame", (0.95, wy - 0.05, 0.95), (1.3, 0.07, 0.86), OAK)      # the window above it: two wide panes
    for s in (-1, 1):
        S.box(f"pane{s}", (0.95 + s * 0.31, wy - 0.09, 0.98), (0.54, 0.02, 0.74), MORNING, bevel=0)
        for k in range(3):
            S.sphere(f"tree{s}{k}", (0.95 + s * 0.31 + 0.17 * (k - 1), wy - 0.1, 0.7 + 0.03 * (k % 2)), (0.1, 0.008, 0.08), HEDGE)
    for j, (x, r, h) in enumerate(((0.36, 0.1, 0.15), (1.62, 0.11, 0.16))):
        S.pot(f"sidepot{j}", x, sy + 0.02, sz, r, h)
        for k in range(11):
            a = math.radians(-75 + 15 * k)
            y = sy + 0.02 + 0.05 * math.cos(3 * k)
            C.tube(f"herb{j}{k}", [(x, y, sz + h), (x + 0.09 * math.sin(a), y - 0.02, sz + h + 0.13 * math.cos(a)), (x + 0.2 * math.sin(a), y - 0.05, sz + h + 0.2 * math.cos(a) - 0.02)],
                   0.022, C.GREEN if k % 2 else C.GREEN_D, [0.6, 1, 0.3])
    S.cyl("jar", (0.72, sy, sz + 0.085), 0.075, 0.17, C.GLASS)
    for k in range(4):                                      # chisels in the jar, handles up
        x = 0.68 + 0.028 * k
        S.capsule(f"chisel{k}", (0.72, sy, sz + 0.1), (x + 0.06 * (k - 1.5), sy - 0.02, sz + 0.25), 0.009, STEEL)
        S.capsule(f"chisel-handle{k}", (x + 0.055 * (k - 1.5), sy - 0.018, sz + 0.22), (x + 0.1 * (k - 1.5), sy - 0.03, sz + 0.35), 0.02, C.ORANGE if k % 2 else BRASS)
    S.capsule("mallet-handle", (0.94, sy - 0.1, sz + 0.05), (1.16, sy + 0.0, sz + 0.05), 0.017, MAPLE)
    m = S.cyl("mallet", (1.18, sy + 0.01, sz + 0.06), 0.06, 0.15, OAK_D)
    m.rotation_euler = (math.radians(90), 0, math.radians(24))
    for k in range(4):
        C.torus(f"rope{k}", (1.36, sy - 0.03, sz + 0.018 + 0.03 * k), 0.095 - 0.004 * k, 0.017, C.SAND)
    for k, (x, h, c) in enumerate(((1.98, 1.0, PLANK), (2.13, 1.2, C.BLOCK_D))):    # boards against the wall
        S.box(f"board{k}", (x, wy - 0.18, h / 2), (0.13, 0.035, h), c, rot=(-7, 0, 0), bevel=0.006)
    C.basket("basket", -1.5, 1.0, 0.0, 0.23, 0.34)           # dowels in a basket
    for k in range(5):
        S.capsule(f"dowel{k}", (-1.56 + 0.03 * k, 1.0 + 0.03 * (k % 2), 0.1), (-1.72 + 0.1 * k, 1.12, 0.72 + 0.06 * (k % 3)), 0.02, C.BLOCK if k % 2 else C.SAND)


def curl(name, x, y, z, r=0.03, turns=1.6, rot=0.0, w=0.035):
    """One wood shaving: a curled ribbon."""
    n, vs = 22, []
    for i in range(n + 1):
        t = 2 * math.pi * turns * i / n
        rr = r * (1 - 0.55 * i / n)
        for s in (-1, 1):
            p = Vector((rr * math.cos(t), s * w / 2 + 0.012 * i / n, rr * math.sin(t) + r))
            p.rotate(Matrix.Rotation(rot, 3, "Z"))
            vs.append(p + Vector((x, y, z)))
    me = bpy.data.meshes.new(name)
    me.from_pydata(vs, [], [(2 * i, 2 * i + 1, 2 * i + 3, 2 * i + 2) for i in range(n)])
    o = bpy.data.objects.new(name, me)
    bpy.context.scene.collection.objects.link(o)
    o.data.materials.append(S.mat(CURL))
    m = o.modifiers.new("t", "SOLIDIFY")
    m.thickness = 0.003


def dressing():
    """Small things on the bench, all behind the row: a hand plane and its shavings."""
    px, py = 0.66, 0.36
    S.box("plane", (px, py, TOP + 0.045), (0.36, 0.1, 0.08), OAK_D, rot=(0, 0, 9), bevel=0.014)
    S.capsule("plane-knob", (px - 0.12, py - 0.02, TOP + 0.08), (px - 0.12, py - 0.02, TOP + 0.13), 0.024, C.ORANGE)
    S.box("plane-iron", (px + 0.0, py, TOP + 0.11), (0.012, 0.07, 0.11), STEEL, rot=(0, 28, 9), bevel=0.002)
    S.capsule("plane-tote", (px + 0.12, py + 0.02, TOP + 0.08), (px + 0.145, py + 0.024, TOP + 0.155), 0.021, C.ORANGE)
    rnd = random.Random(16)
    for k, (x, y) in enumerate(((0.36, 0.42), (0.28, 0.3), (0.43, 0.27), (0.95, 0.44), (1.08, 0.3), (1.24, 0.42))):
        curl(f"curl{k}", x, y, TOP, 0.036 + 0.012 * rnd.random(), 1.7, rnd.uniform(-0.9, 0.9))
    for k, (x, y) in enumerate(((-1.5, -0.75), (0.2, -0.95), (1.45, 0.75), (1.6, 0.35))):
        curl(f"floorcurl{k}", x, y, 0.0, 0.035, 1.6, rnd.uniform(0, 3))


def apron():
    """The leather carpenter's apron over the tunic: a bib, a skirt and two straps."""
    body, n = bpy.data.objects["tla-body"], 14
    def sheet(name, z0, z1, half, lift):
        vs = []
        for z in (z0, z1):
            r = 0.25 + (0.13 - 0.25) * (z - 0.22) / 0.5 + lift
            for i in range(n + 1):
                a = math.radians(-90 - half + 2 * half * i / n)
                vs.append((r * math.cos(a), -0.01 + 0.85 * r * math.sin(a), z))
        me = bpy.data.meshes.new(name)
        me.from_pydata(vs, [], [(i, i + 1, n + 2 + i, n + 1 + i) for i in range(n)])
        o = bpy.data.objects.new(name, me)
        bpy.context.scene.collection.objects.link(o)
        o.data.materials.append(S.mat(APRON))
        m = o.modifiers.new("t", "SOLIDIFY")
        m.thickness = 0.014
        o.parent = body
    sheet("apron-skirt", 0.29, 0.5, 78, 0.012)
    sheet("apron-bib", 0.48, 0.66, 46, 0.016)
    F.ring("apron-belt", body, (0, -0.01, 0.49), 0.2, 0.012, APRON_D).scale = (1, 0.85, 1)
    for s in (-1, 1):
        F.rod(f"apron-strap{s}", body, (s * 0.085, -0.13, 0.65), (s * 0.12, -0.02, 0.73), 0.013, 0.013, APRON_D)


# ---------------------------------------------------------------- the scene
def world(name):
    bpy.context.view_layer.update()
    return bpy.data.objects[name].matrix_world.translation.copy()


def build():
    check_numbers()
    C.start(False)
    room()
    S.box("bench-top", (0.03, 0.04, TOP - 0.045), (2.66, 1.16, 0.09), OAK)
    for x in (-1.2, 1.26):
        for y in (-0.44, 0.52):
            S.box(f"leg{x}{y}", (x, y, (TOP - 0.09) / 2), (0.12, 0.12, TOP - 0.09), OAK_D)
    dressing()
    x, tops = LEFT, []
    for i, (a, _, _) in enumerate(SIDES):
        tops.append(triangle(i, x))
        x += a * U + GAP
    check_meshes(tops)

    # Tlatoāni behind the largest, the tile in both hands. The tile keeps to the free side of the long edge.
    side = TILE * U
    tile_c = Vector((tops[0][0].x + 0.31, 0.17, 0))
    root = C.tla((tile_c.x, 0.8, 0.06), 1.1, facing=0, aim_r=(108, 10, 2), aim_l=(108, 10, 2), tail=-40, head_tilt=-4)
    apron()
    mid = (world("tla-hand-1") + world("tla-hand1")) / 2
    root.location += Vector((tile_c.x - mid.x, tile_c.y + side / 2 * math.cos(TILT) - 0.0 - mid.y, 0))
    mid = (world("tla-hand-1") + world("tla-hand1")) / 2
    S.box("tile", (tile_c.x, tile_c.y, mid.z - side / 2 * math.sin(TILT)), (side, side, 0.026), SLATE, rot=(math.degrees(TILT), 0, 0), bevel=0.004)
    corners = [bpy.data.objects["tile"].matrix_world @ Vector((sx * side / 2, sy * side / 2, 0.013)) for sx, sy in ((-1, -1), (1, -1), (1, 1), (-1, 1))]
    bpy.context.view_layer.update()
    corners = [bpy.data.objects["tile"].matrix_world @ Vector((sx * side / 2, sy * side / 2, 0.013)) for sx, sy in ((-1, -1), (1, -1), (1, 1), (-1, 1))]
    assert min(p.z for p in corners) > TOP + THICK + 0.04, "the tile is held over the triangle, clear of it"
    for p, q in zip(corners, corners[1:] + corners[:1]):
        assert abs((p - q).length / U - TILE) < 1e-4, "a square of side 14 at the same scale"

    # Mācron at the end of the row. The try square touches both legs of the smallest at its right angle.
    q = tops[4][1]
    S.box("try-blade", (q.x - 0.04, q.y - 0.012, TOP + 0.005), (0.16, 0.024, 0.008), STEEL_D, bevel=0.001)
    S.box("try-stock", (q.x + 0.02, q.y + 0.08, TOP + 0.012), (0.04, 0.25, 0.024), OAK_D, bevel=0.004)
    for k in range(3):
        S.sphere(f"rivet{k}", (q.x + 0.02, q.y + 0.0 + 0.05 * k, TOP + 0.024), (0.007, 0.007, 0.003), BRASS)
    m = C.mac((1.1, -0.2, TOP), 0.42, facing=-52, aim_r=(28, 4, 0), aim_l=(20, 16, 0), mood="curious")
    h = world("mac-hand_r")
    m.location += Vector((q.x + 0.032 - h.x, q.y + 0.165 - h.y, 0))
    return tops, corners


def measure(tops, corners):
    """Pixels and visibility, from the camera of the finished scene."""
    sc, cam = bpy.context.scene, bpy.context.scene.camera
    deps = bpy.context.evaluated_depsgraph_get()

    def px(p):
        v = world_to_camera_view(sc, cam, p)
        return round(v.x * S.W, 1), round((1 - v.y) * S.H, 1)

    def seen(p, name):
        o = cam.matrix_world.translation
        p = p + Vector((0, 0, 0.0005))
        hit, loc, _, _, ob, _ = sc.ray_cast(deps, o, (p - o).normalized())
        return hit and (ob.name == name or (loc - p).length < 0.004)

    out = []
    for i, (p, q, r) in enumerate(tops):
        mid = (p + q + r) / 3
        pts = [p * a + q * b + r * (1 - a - b) for a in [k / 24 for k in range(25)] for b in [k / 24 for k in range(25)] if a + b <= 1.0001]
        pts = [mid + (s - mid) * 0.985 for s in pts]
        frac = sum(seen(s, f"tri{i}") for s in pts) / len(pts)
        cs = [seen(mid + (s - mid) * 0.97, f"tri{i}") for s in (p, q, r)]
        P = [px(s) for s in (p, q, r)]
        a, b, c = SIDES[i]
        out.append({"sides": [a, b, c], "area": a * b // 2, "corners_px": P, "width_px": round(P[1][0] - P[0][0]), "height_px": round(P[1][1] - P[2][1]),
                    "corners_seen": sum(cs), "part_seen": round(frac, 3)})
    return {"triangles": out, "tile": {"side": TILE, "area": TILE ** 2, "corners_px": [px(c) for c in corners]}, "size_px": [S.W, S.H]}


if __name__ == "__main__":
    os.makedirs(C.OUT, exist_ok=True)
    tops, corners = build()
    bpy.context.scene.display.light_direction = Vector((-0.12, 0.45, 0.85)).normalized()     # morning light from the front left
    C.shot(NAME, (0.04, -3.05, 3.9), (0.04, 0.24, 0.62), 63)
    got = measure(tops, corners)
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump(got, f, indent=1)
    print(json.dumps(got))
    assert all(t["corners_seen"] == 3 for t in got["triangles"]), "every corner of every triangle is seen"
    print("ok:blockout", NAME)
