"""Block-out for the hero of `ns-space-certificate`: a paper boat drifts by itself and stays inside a hoop under a lamp whose way is known.

    blender-python lean/art/tools/blockout_ns_space_certificate.py OUT_DIR
        # OUT_DIR/ns-space-certificate.png (1600x1000), the exact layer of boat and hoop, and OUT_DIR/counts.json

Asserted: the middle of the hoop is exactly under the lamp; the boat is wholly inside the hoop, but not under the lamp; the hoop is narrower than
the trough and hangs above the water; in the picture too, the boat lies inside the hoop.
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
import exact  # noqa: E402
import scene as S  # noqa: E402

NAME = "ns-space-certificate"
RIM, WATER, HALF, WALL_T, X0, X1 = 0.56, 0.46, 0.42, 0.12, -1.35, 5.0        # trough: height, water level, half width, wall, its ends
RAIL_Z, LAMP = 1.62, Vector((0.32, 0.0, 1.22))
HOOP_R, HOOP_Z = 0.3, WATER + 0.075
BOAT, BOAT_L, BOAT_TURN = Vector((0.43, 0.07, WATER)), 0.26, 24              # a little beside the lamp's place; length; direction
NIGHT, NIGHT_L, WATER_C, TILE, TILE_D, STONE, STONE_D = (0.3, 0.4, 0.62), (0.4, 0.5, 0.7), (0.27, 0.45, 0.62), (0.5, 0.64, 0.74), (0.43, 0.57, 0.69), (0.66, 0.69, 0.74), (0.57, 0.6, 0.67)
BRASS, GLOW, FLAME, PAPER, PAPER_D, OAK, SHAWL, LEAF, LEAF_D = (0.84, 0.66, 0.3), (1.0, 0.9, 0.62), (1.0, 0.76, 0.3), (0.98, 0.97, 0.94), (0.84, 0.86, 0.9), (0.5, 0.36, 0.27), (0.62, 0.42, 0.56), (0.28, 0.45, 0.42), (0.22, 0.37, 0.37)


def terrace():
    S.box("floor", (0, 2, -0.03), (16, 10, 0.04), STONE_D, bevel=0)
    for i in range(-7, 9):
        for j in range(-4, 5):
            if (i + j) % 2:
                S.box(f"slab{i}_{j}", (0.6 * i, 0.6 * j, -0.012), (0.585, 0.585, 0.012), STONE, bevel=0.004)
    S.box("parapet", (0, 2.6, 0.42), (16, 0.25, 0.84), STONE_D, bevel=0.01)
    S.box("parapet-top", (0, 2.6, 0.87), (16, 0.36, 0.08), STONE, bevel=0.012)
    for k in range(26):
        S.sphere(f"hill{k}", (-14 + 1.15 * k, 15 + k % 3, -0.4), (1.5, 0.9, 1.1 + 0.35 * (k % 2)), (0.27, 0.35, 0.52) if k % 2 else (0.24, 0.31, 0.48))
    for j, x in enumerate((-2.2, -0.2, 1.5, 2.7)):
        S.pot(f"pot{j}", x, 2.6, 0.91, 0.15, 0.22)
        for k in range(12):
            a, b = 2 * math.pi * k / 12, 0.8 + 0.2 * math.cos(5 * k)
            p = lambda t, q: (x + 0.3 * t * math.cos(a), 2.6 + 0.3 * t * math.sin(a), 1.13 + q * b)
            C.tube(f"leaf{j}{k}", [p(0.1, 0), p(0.5, 0.24), p(1.0, 0.3), p(1.35, 0.2)], 0.02, LEAF if k % 2 else LEAF_D, [0.8, 1, 0.7, 0.15])


def trough():
    mid, ln = (X0 + X1) / 2, X1 - X0
    for s in (-1, 1):
        S.box(f"wall{s}", (mid, s * (HALF + WALL_T / 2), RIM / 2), (ln, WALL_T, RIM), STONE_D, bevel=0.008)
    S.box("wall-end", (X0 - WALL_T / 2, 0, RIM / 2), (WALL_T, 2 * (HALF + WALL_T), RIM), STONE_D, bevel=0.008)
    n = 0
    for i in range(44):                                      # square tiles outside in front, and inside on the far wall
        x = X0 + 0.07 + 0.14 * i
        for j in range(4):
            S.box(f"tile{n}", (x, -HALF - WALL_T - 0.004, 0.07 + 0.14 * j), (0.132, 0.012, 0.132), TILE if (i + j) % 2 else TILE_D, bevel=0.004)
            n += 1
        S.box(f"intile{i}", (x, HALF - 0.004, RIM - 0.075), (0.132, 0.012, 0.132), TILE if i % 2 else TILE_D, bevel=0.004)
    for s in (-1, 1):
        S.box(f"rim{s}", (mid, s * (HALF + WALL_T / 2), RIM + 0.012), (ln + 0.02, WALL_T + 0.03, 0.03), STONE, bevel=0.01)
    S.box("rim-end", (X0 - WALL_T / 2, 0, RIM + 0.012), (WALL_T + 0.03, 2 * (HALF + WALL_T) + 0.03, 0.03), STONE, bevel=0.01)
    S.box("water", (mid, 0, WATER - 0.02), (ln, 2 * HALF, 0.04), WATER_C, bevel=0)


def rail_and_lamp():
    S.capsule("rail", (X0 - 0.06, 0, RAIL_Z), (X1, 0, RAIL_Z), 0.02, BRASS)
    for x in (X0 - 0.06, 1.95):
        y = 0 if x < 0 else HALF + WALL_T / 2
        S.capsule(f"rail-post{x}", (x, y, RIM), (x, y, RAIL_Z), 0.022, BRASS)
        if y:
            S.capsule(f"rail-arm{x}", (x, y, RAIL_Z), (x, 0, RAIL_Z), 0.018, BRASS)
    x, y, z = LAMP
    S.cyl("lamp-runner", (x, y, RAIL_Z), 0.036, 0.1, BRASS).rotation_euler = (0, math.radians(90), 0)
    S.capsule("lamp-rod", (x, y, RAIL_Z - 0.03), (x, y, z + 0.13), 0.008, BRASS)
    bpy.ops.mesh.primitive_cone_add(vertices=40, radius1=0.1, radius2=0.03, depth=0.07, location=(x, y, z + 0.1))
    S._finish(bpy.context.active_object, "lamp-hat", BRASS)
    S.cyl("lamp-glass", (x, y, z), 0.066, 0.13, GLOW)
    S.sphere("lamp-flame", (x, y - 0.062, z - 0.005), (0.018, 0.008, 0.036), FLAME)
    S.cyl("lamp-foot", (x, y, z - 0.075), 0.082, 0.025, BRASS)


def paper_boat():
    """The folded paper boat that every child knows: a hull with two points and a peak in the middle."""
    c, s = math.cos(math.radians(BOAT_TURN)), math.sin(math.radians(BOAT_TURN))
    at = lambda u, v, w: (BOAT.x + c * u - s * v, BOAT.y + s * u + c * v, BOAT.z + w)
    a, b, h = BOAT_L / 2, BOAT_L * 0.21, BOAT_L * 0.3
    ends = at(-a, 0, h), at(a, 0, h)
    low = at(-0.55 * a, 0, -0.004), at(0.55 * a, 0, -0.004)
    out = []
    for n, v in enumerate((-1, 1)):
        side = at(0, v * b, 0.72 * h)
        for k, pts in enumerate(((ends[0], side, low[0]), (side, low[1], low[0]), (side, ends[1], low[1]))):
            C.poly(f"boat-hull{n}{k}", list(pts), PAPER if n == 0 else PAPER_D, 0.002)
            out.append(f"boat-hull{n}{k}")
    C.poly("boat-peak", [at(-0.42 * a, 0, 0.5 * h), at(0.42 * a, 0, 0.5 * h), at(0, 0, 2.1 * h)], PAPER, 0.004)
    corners = [Vector(p) for p in (*ends, at(0, -b, 0.72 * h), at(0, b, 0.72 * h))]
    return out + ["boat-peak"], corners


def world(name):
    bpy.context.view_layer.update()
    return bpy.data.objects[name].matrix_world.translation.copy()


def build():
    C.start(False)
    terrace()
    trough()
    rail_and_lamp()
    boat, corners = paper_boat()
    C.torus("hoop", (LAMP.x, LAMP.y, HOOP_Z), HOOP_R, 0.011, BRASS)
    # Tlatoāni behind the trough draws the lamp along the rail by a cord
    C.tla((-0.72, 0.98, 0), 1.25, facing=20, aim_r=(20, 12, 0), aim_l=(112, 44, 0), tail=30, head_tilt=4)
    body = bpy.data.objects["tla-body"]
    bpy.ops.mesh.primitive_cone_add(vertices=48, radius1=0.285, radius2=0.12, depth=0.24)
    o = S._finish(bpy.context.active_object, "tla-shawl", SHAWL)
    o.parent, o.location, o.scale = body, (0, -0.01, 0.62), (1, 0.86, 1)
    h = world("tla-hand1")
    ring = Vector((0.06, 0.0, RAIL_Z - 0.03))
    S.sphere("cord-ring", ring, (0.022,) * 3, BRASS)
    C.tube("cord-hand", [h + Vector((0, 0, -0.16)), h, (h + ring) / 2 + Vector((0, 0, -0.03)), ring], 0.006, PAPER_D)
    S.capsule("cord-rail", ring, (LAMP.x - 0.04, 0, RAIL_Z - 0.03), 0.006, PAPER_D)
    # Mācron walks on the far rim and holds the hoop flat above the water
    C.mac((1.02, HALF + WALL_T / 2, RIM + 0.027), 0.5, facing=-42, aim_r=(72, 6, 0), aim_l=(22, 20, 0), mood="curious")
    m = world("mac-hand_r")
    u = Vector((m.x - LAMP.x, m.y - LAMP.y, 0)).normalized()
    S.capsule("hoop-handle", Vector((LAMP.x, LAMP.y, HOOP_Z)) + u * HOOP_R, m + (m - Vector((LAMP.x, LAMP.y, HOOP_Z))).normalized() * 0.03, 0.01, OAK)
    for o in bpy.data.objects:
        if o.name.startswith(("leaf", "hill", "cord", "rail", "lamp", "hoop", "boat")):
            o.display.show_shadows = False
    mid = Vector((LAMP.x, LAMP.y, 0))
    far = max((Vector((c.x, c.y, 0)) - mid).length for c in corners)
    off = (Vector((BOAT.x, BOAT.y, 0)) - mid).length
    print("boat beside the lamp by", round(off, 3), "its farthest point", round(far, 3), "of", HOOP_R, "hand", [round(v, 2) for v in h])
    assert far < HOOP_R - 0.02 and off > 0.08, "the boat is inside the hoop, and not exactly under the lamp"
    assert HOOP_R < HALF - 0.05 and HOOP_Z > WATER + 0.04, "the hoop is narrower than the trough and does not touch the water"
    return boat, corners, round(off, 3), round(far, 3)


if __name__ == "__main__":
    os.makedirs(C.OUT, exist_ok=True)
    boat, corners, off, far = build()
    C.SKY = NIGHT
    bpy.context.scene.display.light_direction = Vector((0.2, 0.3, 0.93)).normalized()
    C.shot(NAME, (0.2, -2.9, 1.95), (0.18, 0.3, 0.86), 39)
    sc, cam = bpy.context.scene, bpy.context.scene.camera

    def px(p):
        v = world_to_camera_view(sc, cam, Vector(p))
        return v.x * S.W, (1 - v.y) * S.H

    ring = [px((LAMP.x + HOOP_R * math.cos(math.radians(a)), LAMP.y + HOOP_R * math.sin(math.radians(a)), HOOP_Z)) for a in range(0, 360, 5)]

    def within(q):
        n = 0
        for (x1, y1), (x2, y2) in zip(ring, ring[1:] + ring[:1]):
            if (y1 > q[1]) != (y2 > q[1]) and q[0] < (x2 - x1) * (q[1] - y1) / (y2 - y1) + x1:
                n += 1
        return n % 2 == 1

    assert all(within(px(c)) for c in corners), "in the picture too, the hull lies inside the hoop"
    assert px((X1, 0, RIM))[0] > S.W, "the trough leaves the picture"
    over = boat + ["hoop", "hoop-handle"]
    seen = {k: v["part_seen"] for k, v in exact.layers(C.OUT, NAME, ["boat-peak", "hoop", "hoop-handle"], over, bare=over).items()}
    print(seen)
    assert min(seen.values()) > 0.75
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump({"lamps": 1, "boats": 1, "hoops": 1, "boatBesideTheLampM": off, "boatFarthestPointM": far, "hoopRadiusM": HOOP_R, "troughHalfWidthM": HALF, "partSeen": seen, "size_px": [S.W, S.H]}, f, indent=1)
    print("ok:blockout", NAME)
