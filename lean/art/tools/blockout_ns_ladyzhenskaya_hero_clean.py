"""Block-out for a repaired hero of `ns-ladyzhenskaya`, a proposal: nothing stands before a mound, so the layer has whole edges.

The operator chose a painting of the older layout (`blockout_ns_ladyzhenskaya.py`, picture 45). This one replaces nothing until the operator says so.
Two mounds in a raked sand garden, one low and wide, one tall and narrow.

    blender-python lean/art/tools/blockout_ns_ladyzhenskaya_hero_clean.py OUT_DIR
        # OUT_DIR/ns-ladyzhenskaya-hero-clean.png (1600x1000), the exact layer of the mounds, and OUT_DIR/counts.json

A mound is A exp(-r^2 / 2 w^2). Asserted: the narrow one is taller, its steepest side is more than five times as steep, both hold the same sand,
and the inequality holds for both with one constant (for such a mound the three integrals are known exactly).
"""
import json
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bpy  # noqa: E402
from mathutils import Vector  # noqa: E402
import blockout_classics as C  # noqa: E402
import courtyard as yard  # noqa: E402
import exact  # noqa: E402
import scene as S  # noqa: E402

NAME = "ns-ladyzhenskaya-hero-clean"
BED = 0.06                                                   # height of the flat sand
MOUNDS = {"low": (Vector((-0.42, -0.1, BED)), 0.19, 0.27), "tall": (Vector((0.6, -0.1, BED)), 0.76, 0.135)}     # place, height A, width w
SAND, SAND_L, SAND_D, WOOD, WOOD_D, GRASS, GRASS_D, LEAF, STRAW, STRAW_D, SKY, PANE, FRAME, STEEL = (0.93, 0.84, 0.68), (0.95, 0.87, 0.73), (0.85, 0.75, 0.58), (0.5, 0.35, 0.24), (0.4, 0.27, 0.18), (0.56, 0.66, 0.4), (0.5, 0.6, 0.36), (0.36, 0.52, 0.32), (0.91, 0.78, 0.46), (0.76, 0.6, 0.3), (0.7, 0.86, 0.95), (0.8, 0.9, 0.91), (0.93, 0.94, 0.92), (0.66, 0.69, 0.72)


def garden():
    S.box("lawn", (0, 4, -0.03), (30, 20, 0.04), GRASS, bevel=0)
    S.box("bed", (0.05, 0.05, BED / 2), (3.5, 2.3, BED), SAND, bevel=0)
    for s in (-1, 1):
        S.box(f"border-x{s}", (0.05 + s * 1.8, 0.05, 0.06), (0.1, 2.5, 0.14), WOOD, bevel=0.012)
        S.box(f"border-y{s}", (0.05, 0.05 + s * 1.2, 0.06), (3.7, 0.1, 0.14), WOOD, bevel=0.012)
    for k in range(37):                                      # straight rake lines; round a mound they stop
        y = -1.08 + 0.0617 * k
        x0, runs = -1.66, []
        for c, _, w in sorted(MOUNDS.values(), key=lambda m: m[0].x):
            d = (2.55 * w) ** 2 - (y - c.y) ** 2
            if d > 0:
                runs.append((x0, c.x - math.sqrt(d)))
                x0 = c.x + math.sqrt(d)
        runs.append((x0, 1.76))
        for j, (a, b) in enumerate(runs):
            if b - a > 0.05:
                S.capsule(f"rake-line{k}{j}", (a, y, BED - 0.004), (b, y, BED - 0.004), 0.009, SAND_D if k % 2 else SAND_L)
    gx, gy = -1.5, 5.2                                       # the greenhouse behind
    S.box("house", (gx, gy, 0.75), (3.6, 1.6, 1.5), PANE, bevel=0)
    S.box("roof", (gx, gy, 1.72), (3.7, 1.0, 1.0), PANE, rot=(45, 0, 0), bevel=0)
    for k in range(7):
        S.box(f"house-bar{k}", (gx - 1.8 + 0.6 * k, gy - 0.82, 0.75), (0.05, 0.05, 1.5), FRAME, bevel=0)
    for z in (0.03, 0.75, 1.5):
        S.box(f"house-rail{z}", (gx, gy - 0.82, z), (3.65, 0.05, 0.05), FRAME, bevel=0)
    for k in range(18):
        S.sphere(f"hedge{k}", (-11 + 1.3 * k, 8.5, 0.6), (0.95, 0.6, 0.9 + 0.2 * (k % 3)), LEAF)
    for k, (x, y) in enumerate(((-2.3, 1.9), (2.5, 1.7), (2.2, 2.6))):
        for j in range(5):
            S.sphere(f"bush{k}{j}", (x + 0.2 * math.cos(1.26 * j), y + 0.14 * math.sin(1.26 * j), 0.17 + 0.06 * (j % 2)), (0.2, 0.2, 0.2), LEAF if j % 2 else GRASS_D)


def mounds():
    slope, sand, need = {}, {}, {}
    for n, (c, A, w) in MOUNDS.items():
        C.heap(f"mound-{n}", c.x, c.y, A, w, SAND, BED)
        slope[n] = A / w * math.exp(-0.5)                    # at the distance w from the middle
        sand[n] = 2 * math.pi * A * w * w
        # integrals of u^4, u^2 and |Du|^2: pi A^4 w^2 / 2, pi A^2 w^2, pi A^2; so the constant that is needed is 1 / (2 pi), whatever A and w
        need[n] = (math.pi * A ** 4 * w ** 2 / 2) / (math.pi * A ** 2 * w ** 2 * math.pi * A ** 2)
    assert MOUNDS["tall"][1] > MOUNDS["low"][1] and MOUNDS["tall"][2] < MOUNDS["low"][2], "the narrow one is taller"
    assert slope["tall"] > 5 * slope["low"], "and clearly steeper"
    assert abs(sand["tall"] - sand["low"]) < 1e-9 and abs(need["tall"] - need["low"]) < 1e-12 and abs(need["low"] - 1 / (2 * math.pi)) < 1e-12
    return ["mound-low", "mound-tall"], {k: round(v, 3) for k, v in slope.items()}


def world(name):
    bpy.context.view_layer.update()
    return bpy.data.objects[name].matrix_world.translation.copy()


def build():
    C.start(False)
    garden()
    over, slope = mounds()
    # Tlatoāni left behind the low mound with straw hat and rake. Nothing painted stands before a mound: it would cut a notch into the layer
    C.tla((-1.31, 1.07, BED), 1.05, facing=10, aim_r=(78, -4, 0), aim_l=(20, 10, 0), tail=-58)
    yard.tail_out(1)                                         # the rake is on the other side
    head = bpy.data.objects["tla-head"]
    o = S.cyl("hat-brim", (0, 0.02, 0.2), 0.43, 0.022, STRAW)
    o.parent, o.rotation_euler = head, (math.radians(-6), 0, 0)
    S.sphere("hat-top", (0, 0.03, 0.235), (0.235, 0.225, 0.15), STRAW).parent = head
    o = C.torus("hat-band", (0, 0.03, 0.245), 0.232, 0.014, STRAW_D)
    o.parent = head
    h = world("tla-hand-1") + Vector((0, -0.04, 0))
    foot = Vector((h.x - 0.1, h.y - 0.1, BED + 0.05))
    S.capsule("rake-stick", foot, foot + (h - foot) * 1.3, 0.014, WOOD)
    S.box("rake-head", foot, (0.36, 0.035, 0.035), WOOD_D, bevel=0.006)
    for k in range(7):
        S.capsule(f"rake-tooth{k}", foot + Vector((-0.15 + 0.05 * k, 0, 0)), foot + Vector((-0.15 + 0.05 * k, -0.01, -0.055)), 0.008, WOOD_D)
    # Mācron at the right of the tall mound holds the trowel beside its steep side, without a touch
    C.mac((1.32, -0.2, BED), 0.56, facing=-34, aim_r=(92, 0, 0), aim_l=(22, 20, 0), mood="happy")
    m = world("mac-hand_r")
    c, A, w = MOUNDS["tall"]
    r = w * math.sqrt(2 * math.log(A / max(m.z - BED, 0.05)))
    out = Vector((m.x - c.x, m.y - c.y, 0)).normalized()
    side = Vector((c.x, c.y, m.z)) + out * (r + 0.13)
    S.capsule("trowel-stick", m + (m - side).normalized() * 0.03, side, 0.01, WOOD_D)
    S.sphere("trowel", side + out * 0.004, (0.03, 0.045, 0.062), STEEL).rotation_euler = (0, 0, math.atan2(out.y, out.x))
    print("hands", [round(v, 2) for v in h], [round(v, 2) for v in m], "side", [round(v, 2) for v in side])
    bpy.context.view_layer.update()
    for o in bpy.data.objects:                               # what a friend holds counts as a part of the friend in exact.apart
        who = "tla" if o.name.startswith(("rake-stick", "rake-head", "rake-tooth")) else "mac" if o.name.startswith("trowel") else None
        if who:
            root, at = bpy.data.objects[f"{who}-root"], o.matrix_world.copy()
            o.parent = root
            o.matrix_world = at
    for o in bpy.data.objects:
        if o.name.startswith(("rake-line", "hat", "house", "roof", "hedge")):
            o.display.show_shadows = False
    return over, slope


if __name__ == "__main__":
    os.makedirs(C.OUT, exist_ok=True)
    over, slope = build()
    C.SKY = SKY
    bpy.context.scene.display.light_direction = Vector((0.72, 0.16, 0.68)).normalized()
    C.shot(NAME, (-0.05, -3.5, 0.86), (-0.05, 0.2, 0.68), 37)
    seen = {k: v["part_seen"] for k, v in exact.layers(C.OUT, NAME, over, over, bare=over).items()}
    print(slope, seen)
    assert seen["mound-tall"] == 1, "nothing stands before the tall mound"
    gap = exact.apart(C.OUT, NAME)
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump({"mounds": 2, "steepestSide": slope, "sameSand": True, "partSeen": seen, "gapToTheFriends_px": gap, "size_px": [S.W, S.H]}, f, indent=1)
    print("ok:blockout", NAME)
