"""Block-out for scene 1 of `ns-clay-definitions`: five test tiles; three are stamped, one is next, one is too large for the box.

    blender-python lean/art/tools/blockout_ns_clay_definitions_scene_1.py OUT_DIR

The tiles are the tests of the page: rest and constant flows are solutions, the flow v(x) = x is none. Asserted: five tiles, three stamps;
four tiles fit into a compartment and the one with the arrows that point away from the middle does not.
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

NAME = "ns-clay-definitions-scene-1"
TOP, HOLE, TILE, BIG = 0.5, 0.25, 0.22, 0.31                 # bench; inside of a compartment; side of a tile and of the large one
WALL, WALL_D, FLOOR, PINE, PINE_D, BENCH, CLAY, TEAL, WAX, BACK, SHELF = (0.9, 0.93, 0.89), (0.55, 0.74, 0.74), (0.82, 0.76, 0.66), (0.86, 0.71, 0.5), (0.74, 0.57, 0.37), (0.5, 0.35, 0.24), (0.96, 0.93, 0.86), (0.05, 0.5, 0.52), (0.76, 0.2, 0.18), (0.78, 0.9, 0.9), (0.62, 0.45, 0.3)
TILES = [(-0.88, "rest", True), (-0.6, "right", True), (-0.32, "up", True), (0.06, "out", False), (0.46, "slope", False)]
TRAY_Y = -0.335


def workshop():
    S.box("floor", (0, 1, -0.02), (12, 9, 0.04), FLOOR, bevel=0)
    S.box("wall", (0, 1.9, 1.5), (12, 0.05, 3.4), WALL, bevel=0)
    for i in range(-12, 13):                                 # a band of small wall tiles
        for j in range(3):
            S.box(f"wtile{i}_{j}", (0.3 * i, 1.86, 0.75 + 0.2 * j), (0.285, 0.03, 0.185), WALL_D if (i + j) % 2 else (0.68, 0.84, 0.83), bevel=0.004)
    S.box("shelf", (1.0, 1.75, 1.72), (1.5, 0.24, 0.05), SHELF, bevel=0.008)
    for k, (x, r, h, c) in enumerate(((0.5, 0.1, 0.22, (0.8, 0.5, 0.36)), (0.82, 0.08, 0.3, (0.93, 0.88, 0.78)), (1.15, 0.12, 0.18, (0.4, 0.58, 0.5)), (1.5, 0.09, 0.26, (0.8, 0.5, 0.36)))):
        S.cyl(f"jug{k}", (x, 1.72, 1.745 + h / 2), r, h, c)
    S.bench(TOP, (2.7, 1.1), y=0.0)


def box():
    """Four equal compartments; it stands open to the viewer."""
    s, x0, y = HOLE + 0.03, -0.02, 0.24
    for i in range(2):
        for j in range(2):
            cx, cz = x0 + (i - 0.5) * s, TOP + 0.015 + (j + 0.5) * s
            S.box(f"box-back{i}{j}", (cx, y + 0.1, cz), (s, 0.01, s), BACK, bevel=0)
    for k in range(3):
        S.box(f"box-v{k}", (x0 + (k - 1) * s, y, TOP + 0.015 + s), (0.03, 0.2, 2 * s + 0.03), PINE, bevel=0.004)
        S.box(f"box-h{k}", (x0, y, TOP + 0.015 + k * s), (2 * s + 0.03, 0.2, 0.03), PINE, bevel=0.004)


def arrow(name, c, ang, length, z):
    u = Vector((math.cos(ang), math.sin(ang), 0))
    v = Vector((-u.y, u.x, 0))
    L, w = length, 0.011
    g = [(-L / 2, -w), (L / 2 - 0.035, -w), (L / 2 - 0.035, -0.026), (L / 2, 0), (L / 2 - 0.035, 0.026), (L / 2 - 0.035, w), (-L / 2, w)]
    C.poly(name, [Vector((c[0], c[1], z)) + u * a + v * b for a, b in g], TEAL, 0.004)


def tile(k, x, kind, stamped):
    side = BIG if kind == "out" else TILE
    z = TOP + 0.03
    y = TRAY_Y
    S.box(f"tile{k}", (x, y, z + 0.012), (side, side, 0.024), CLAY, bevel=0.006)
    z += 0.027
    if kind == "rest":
        S.cyl(f"tile{k}-dot", (x, y, z), 0.018, 0.004, TEAL)
    elif kind == "out":
        for i in range(8):
            a = math.pi / 4 * i
            arrow(f"tile{k}-a{i}", (x + 0.085 * math.cos(a), y + 0.085 * math.sin(a)), a, 0.09, z)
    else:
        a = {"right": 0.0, "up": math.pi / 2, "slope": math.radians(35)}[kind]
        for i in (-1, 1):
            arrow(f"tile{k}-a{i}", (x - 0.045 * i * math.sin(a), y + 0.045 * i * math.cos(a) + (0.02 if a == 0 else 0)), a, 0.14, z)
    if stamped:                                              # a round red mark in the lower right corner
        at = (x + side * 0.33, y - side * 0.33, z + 0.002)
        S.cyl(f"stamped{k}", at, 0.026, 0.004, WAX)
    return side


def world(name):
    bpy.context.view_layer.update()
    return bpy.data.objects[name].matrix_world.translation.copy()


def build():
    C.start(False)
    workshop()
    box()
    S.box("tray", (-0.215, TRAY_Y, TOP + 0.012), (1.62, 0.36, 0.024), PINE_D, bevel=0.006)
    for s in (-1, 1):
        S.box(f"tray-x{s}", (-0.215 + 0.815 * s, TRAY_Y, TOP + 0.022), (0.03, 0.39, 0.045), PINE, bevel=0.005)
        S.box(f"tray-y{s}", (-0.215, TRAY_Y + 0.185 * s, TOP + 0.022), (1.66, 0.03, 0.045), PINE, bevel=0.005)
    sides = [tile(k, *t) for k, t in enumerate(TILES)]
    fits = [s < HOLE for s in sides]
    assert len(sides) == 5 and fits == [True, True, True, False, True], "four tiles fit into a compartment, one is too large"
    assert all(f for f, t in zip(fits, TILES) if t[2]) and sum(t[2] for t in TILES) == 3, "three stamps, all on tiles that fit"
    assert all(b[0] - a[0] > (p + q) / 2 + 0.02 for a, b, p, q in zip(TILES, TILES[1:], sides, sides[1:]))
    C.tla((-0.72, 0.8, 0), 1.3, facing=14, aim_r=(20, 12, 0), aim_l=(20, 12, 0), tail=58)
    # Mācron at the right end of the tray holds the stamp over the next tile
    C.mac((0.74, 0.08, TOP), 0.58, facing=-58, aim_r=(80, -6, 0), aim_l=(20, 16, 0), mood="happy")
    m = world("mac-hand_r")
    d = Vector((TILES[4][0] + 0.09, TRAY_Y + 0.03, 0)) - Vector((m.x, m.y, 0))
    for o in bpy.data.objects:
        if o.name.startswith("mac") and o.parent is None:
            o.location += d
    m = world("mac-hand_r")
    print("hand", [round(v, 3) for v in m])
    S.cyl("stamp-foot", (m.x, m.y - 0.012, m.z - 0.055), 0.034, 0.03, WAX)
    S.cyl("stamp-neck", (m.x, m.y - 0.012, m.z - 0.02), 0.014, 0.05, SHELF)
    S.sphere("stamp-knob", (m.x, m.y - 0.012, m.z + 0.02), (0.026, 0.026, 0.026), SHELF)
    feet = min((o.matrix_world @ v.co).x for o in bpy.data.objects if o.name.startswith("mac-foot") for v in o.data.vertices)
    print("feet", round(feet, 3))
    assert feet > -0.215 + 0.83, "Mācron stands beside the tray, not in it"
    assert m.z - 0.07 > TOP + 0.075, "the stamp has not touched the tile yet"
    for o in bpy.data.objects:
        if o.name.startswith(("wtile", "jug", "shelf", "tile", "stamp", "tray")):
            o.display.show_shadows = False
    return [o.name for o in bpy.data.objects if o.name.startswith(("tile", "stamp", "tray", "box"))]


if __name__ == "__main__":
    S.W, S.H = 1200, 750
    os.makedirs(C.OUT, exist_ok=True)
    over = build()
    hand = C.holding("mac", -1)                              # in the layer, and in the bare layout too
    C.SKY = WALL
    bpy.context.scene.display.light_direction = Vector((0.2, 0.2, 0.96)).normalized()
    C.shot(NAME, (-0.05, -2.7, 2.05), (-0.05, 0.05, 0.75), 37)
    ask = [f"tile{k}" for k in range(5)] + [f"stamped{k}" for k in range(3)]
    seen = {k: v["part_seen"] for k, v in exact.layers(C.OUT, NAME, ask, over + [hand], bare=over).items()}
    print(seen)
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump({"tiles": 5, "stamped": 3, "fit": 4, "tooLarge": 1, "compartments": 4, "sideOfACompartmentM": HOLE, "sidesOfTheTilesM": [TILE, BIG], "partSeen": seen, "size_px": [S.W, S.H]}, f, indent=1)
    print("ok:blockout", NAME)
