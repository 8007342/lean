"""Block-out for the hero of `ns-plane-max-spin`: one warm patch in a shallow tiled pool, a long thermometer, a slate with one line.

    blender-python lean/art/tools/blockout_ns_plane_max_spin.py OUT_DIR
        # OUT_DIR/ns-plane-max-spin.png (1600x1000) and OUT_DIR/counts.json

The warmth is computed for each tile, exp(-r^2 / 2 w^2) round one middle, so there is one hottest place and no other. Asserted: the
warmth falls strictly with the distance from the middle, the thermometer stands in the hottest tile, the water is shallow, and the
top of the red column is below the chalk line, in the scene and in the picture. Rays check that the tiles are seen.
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
import scene as S  # noqa: E402

NAME = "ns-plane-max-spin"
TOP, HX, HY, RIM, T = 0.36, 1.25, 0.72, 0.17, 0.1        # rim height, half sides of the water, width of the rim, side of a tile
DEPTH, WATER = 0.03, 0.04                                  # depth of the water; its surface lies this far under the rim
WARM, WIDTH = Vector((0.15, -0.05, 0)), 0.27               # middle of the warm patch (on a tile's middle) and its width
READING = 0.8                                              # the reading as a part of the height of the chalk line above the rim
BLUE, BLUE_D, EMBER, GROUT = (0.42, 0.64, 0.8), (0.35, 0.56, 0.74), (0.95, 0.27, 0.13), (0.72, 0.8, 0.85)
MARBLE, MARBLE_D, WALL, WALL_D, FLOOR, FLOOR_D = (0.93, 0.92, 0.9), (0.84, 0.85, 0.85), (0.86, 0.9, 0.92), (0.78, 0.84, 0.88), (0.8, 0.82, 0.83), (0.74, 0.77, 0.79)
SLATE, CHALK, GLASS, OAK, OAK_D, CLOTH = (0.2, 0.24, 0.27), (0.98, 0.98, 0.95), (0.9, 0.96, 0.98), (0.6, 0.42, 0.26), (0.44, 0.29, 0.17), (0.93, 0.72, 0.62)


def warmth(x, y):
    return math.exp(-((x - WARM.x) ** 2 + (y - WARM.y) ** 2) / (2 * WIDTH ** 2))


def pool():
    """The tiles lie under a hand's breadth of nothing: shallow water. Their colour is the warmth."""
    z = TOP - WATER - DEPTH
    S.box("base", (0, 0, (z - 0.03) / 2), (2 * (HX + RIM) - 0.06, 2 * (HY + RIM) - 0.06, z - 0.03), MARBLE_D, bevel=0.01)
    S.box("bed", (0, 0, z - 0.02), (2 * HX, 2 * HY, 0.036), GROUT, bevel=0)
    for s in (-1, 1):
        S.box(f"rim-long{s}", (0, s * (HY + RIM / 2), (TOP + z - 0.05) / 2), (2 * (HX + RIM), RIM, TOP - z + 0.05), MARBLE, bevel=0.018)
        S.box(f"rim-short{s}", (s * (HX + RIM / 2), 0, (TOP + z - 0.05) / 2), (RIM, 2 * HY, TOP - z + 0.05), MARBLE, bevel=0.018)
    tiles = []
    nx, ny = round(2 * HX / T), round(2 * HY / T)
    for i in range(nx):
        for j in range(ny):
            x, y = -HX + (i + 0.5) * 2 * HX / nx, -HY + (j + 0.5) * 2 * HY / ny
            h, k = HX / nx - 0.004, HY / ny - 0.004
            w = warmth(x, y)
            cold = BLUE if (i + j) % 2 else BLUE_D
            c = tuple(round(a + (b - a) * w, 3) for a, b in zip(cold, EMBER))
            C.poly(f"tile{len(tiles)}", [(x - h, y - k, z + 0.001), (x + h, y - k, z + 0.001), (x + h, y + k, z + 0.001), (x - h, y + k, z + 0.001)], c)
            tiles.append((math.hypot(x - WARM.x, y - WARM.y), w, x, y))
    order = sorted(tiles)
    assert all(b[1] < a[1] for a, b in zip(order, order[1:]) if b[0] > a[0] + 1e-9), "strongest in the middle, weaker all the way out"
    assert max(warmth(s * HX, WARM.y) for s in (-1, 1)) < 0.01 and max(warmth(WARM.x, s * HY) for s in (-1, 1)) < 0.06, "one patch, inside the pool"
    return tiles, order[0]


def room():
    S.box("floor", (0, 2, -0.02), (14, 12, 0.02), FLOOR_D, bevel=0)
    for i in range(-8, 9):
        for j in range(-4, 7):
            S.box(f"floortile{i}_{j}", (i * 0.55, j * 0.55, -0.006), (0.53, 0.53, 0.014), FLOOR if (i + j) % 2 else FLOOR_D, bevel=0.006)
    wy = 3.0
    S.box("wall", (0, wy + 0.05, 1.5), (12, 0.1, 3.0), WALL, bevel=0)
    S.box("wall-band", (0, wy - 0.02, 0.55), (12, 0.05, 1.1), WALL_D, bevel=0)
    S.box("wall-rail", (0, wy - 0.05, 1.12), (12, 0.09, 0.06), MARBLE, bevel=0.01)
    S.box("bench", (0.75, wy - 0.4, 0.38), (2.1, 0.45, 0.07), OAK)
    for x in (-0.1, 1.6):
        S.box(f"bench-leg{x}", (x, wy - 0.4, 0.17), (0.09, 0.36, 0.34), OAK_D)
    for k, (x, z, c) in enumerate(((0.15, 0.49, CLOTH), (0.42, 0.49, MARBLE), (0.285, 0.67, (0.7, 0.82, 0.88)))):     # rolled cloths
        o = S.cyl(f"roll{k}", (x, wy - 0.42, z + 0.03), 0.12, 0.36, c)
        o.rotation_euler = (math.radians(90), 0, 0)
    C.basket("basket", 1.25, wy - 0.42, 0.42, 0.17, 0.2)
    for j, (x, y, r, h) in enumerate(((-2.25, 1.75, 0.26, 0.38), (2.2, 1.85, 0.26, 0.4), (2.25, -0.15, 0.2, 0.28))):
        S.pot(f"pot{j}", x, y, 0, r, h)
        for k in range(13):
            a, b = 2 * math.pi * k / 13, 0.8 + 0.2 * math.cos(5 * k)
            p = lambda t, q: (x + 1.7 * r * t * math.cos(a), y + 1.7 * r * t * math.sin(a), h + q * b)
            C.tube(f"leaf{j}{k}", [p(0.1, 0), p(0.5, 0.36), p(1.0, 0.44), p(1.35, 0.3)], 0.03, C.GREEN if k % 2 else C.GREEN_D, [0.8, 1, 0.7, 0.15])


def world(name):
    bpy.context.view_layer.update()
    return bpy.data.objects[name].matrix_world.translation.copy()


def build():
    C.start(False)
    room()
    tiles, hottest = pool()
    foot = Vector((hottest[2], hottest[3], TOP - WATER - DEPTH + 0.01))
    # Tlatoāni behind the pool on the left, the slate upright in both hands, a bath cloth over one shoulder
    C.tla((-0.85, HY + RIM + 0.28, 0), 1.15, facing=12, aim_r=(82, -6, 0), aim_l=(82, -6, 0), tail=48, head_turn=14)
    mid = (world("tla-hand-1") + world("tla-hand1")) / 2
    c = mid + Vector((0.0, -0.045, 0.0))
    ang = math.radians(12)
    S.box("slate-frame", c, (0.46, 0.03, 0.34), OAK_D, rot=(0, 0, 12), bevel=0.008)
    front = Vector((math.sin(ang), -math.cos(ang), 0))
    S.box("slate", c + front * 0.012, (0.4, 0.014, 0.28), SLATE, rot=(0, 0, 12), bevel=0.002)
    line = c + front * 0.021 + Vector((0, 0, 0.05))
    S.box("chalk-line", line, (0.32, 0.006, 0.014), CHALK, rot=(0, 0, 12), bevel=0.002)
    body = bpy.data.objects["tla-body"]
    for k, (y, z, h, t) in enumerate(((-0.215, 0.55, 0.32, 14), (-0.03, 0.735, 0.34, 88), (0.15, 0.55, 0.34, 166))):
        o = S.box(f"tla-cloth{k}", (0, 0, 0), (0.13, 0.025, h), CLOTH, bevel=0.008)
        o.parent, o.location, o.rotation_euler = body, (0.13, y, z), (math.radians(90 if k == 1 else -t), 0, 0)
    # Mācron on the right-hand rim leans the thermometer into the hottest tile
    mac = Vector((HX + RIM / 2 - 0.35, HY + RIM / 2, TOP))
    C.mac(mac, 0.46, facing=-38, aim_r=(72, 4, 6), aim_l=(18, 18, 0), mood="curious")
    hand = world("mac-hand_r")
    axis = (hand - foot).normalized()
    top = foot + axis * ((hand - foot).length + 0.2)
    reading_z = TOP + READING * (line.z - TOP)
    red = foot + axis * ((min(reading_z, top.z - 0.04) - foot.z) / axis.z)
    S.capsule("thermo-red", foot, red, 0.013, EMBER)
    S.capsule("thermo-glass", red, top, 0.0135, GLASS)
    S.sphere("thermo-bulb", foot + axis * 0.02, (0.03,) * 3, EMBER)
    S.sphere("thermo-cap", top, (0.02,) * 3, OAK_D)
    assert red.z < line.z, "the reading is below the chalk line"
    assert 0 < DEPTH <= 0.05, "no deeper than a finger"
    return tiles, line, red, foot


def measure(tiles, line, red, foot):
    sc, cam = bpy.context.scene, bpy.context.scene.camera
    deps, o = bpy.context.evaluated_depsgraph_get(), cam.matrix_world.translation

    def px(p):
        v = world_to_camera_view(sc, cam, p)
        return [round(v.x * S.W), round((1 - v.y) * S.H)]

    seen, by = 0, {}
    for i, (_, _, x, y) in enumerate(tiles):
        p = Vector((x, y, TOP - WATER - DEPTH + 0.001))
        hit, _, _, _, ob, _ = sc.ray_cast(deps, o, (p - o).normalized())
        if hit and ob.name == f"tile{i}":
            seen += 1
        else:
            k = ob.name if hit else "nothing"
            by[k] = by.get(k, 0) + 1
    a, b = px(line), px(red)
    print("tiles", len(tiles), "seen", seen, by, "line", a, "reading", b)
    assert b[1] > a[1], "in the picture too, the reading is below the line"
    assert seen >= 0.7 * len(tiles), "the tiles show through"
    return {"warmPatches": 1, "thermometers": 1, "slates": 1, "chalkLines": 1, "tiles": len(tiles), "tilesSeen": seen, "tilesHiddenBy": by,
            "px": {"chalkLine": a, "reading": b, "hottest": px(foot)}, "size_px": [S.W, S.H]}


if __name__ == "__main__":
    os.makedirs(C.OUT, exist_ok=True)
    facts = build()
    bpy.context.scene.display.light_direction = Vector((0.1, 0.25, 0.96)).normalized()      # white light from the roof
    C.shot(NAME, (0.0, -3.35, 2.75), (-0.05, 0.36, 0.5), 37)
    got = measure(*facts)
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump(got, f, indent=1)
    print("ok:blockout", NAME)
