"""Block-out for the hero of `ns-space-continuation`: a mill channel whose water stays below a painted band, before and behind an open gate.

    blender-python lean/art/tools/blockout_ns_space_continuation.py OUT_DIR
        # OUT_DIR/ns-space-continuation.png (1600x1000), the exact layer of the band, and OUT_DIR/counts.json

The channel runs away from the viewer and out of sight under trees. Heights: the coping is 0, the band lies below it, the water a hand below the band.
Asserted: water below band in the scene and in the picture, on both sides of the gate; the open gate hangs clear above the band; water
is seen behind the gate; the band on the staff is level with the band on the wall.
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

NAME = "ns-space-continuation"
HALF, NEAR, FAR = 0.52, -4.0, 18.0                           # half the width of the channel; it runs from NEAR to FAR
BAND, BAND_H, WATER = -0.17, 0.08, -0.46                     # middle and height of the band; the level of the water
GATE_Y, GATE_LOW, GATE_H, BEAM = 1.7, 0.12, 0.42, 1.2        # the gate: place, lower edge when open, height of its board, height of the beam
BLUE, BLUE_L, STONE1, STONE2, STONE3, COPING = (0.36, 0.6, 0.72), (0.55, 0.76, 0.84), (0.6, 0.62, 0.6), (0.54, 0.56, 0.55), (0.65, 0.66, 0.63), (0.78, 0.76, 0.7)
WET, RED, OAK, OAK_D, IRON, BOOT = (0.42, 0.46, 0.46), (0.85, 0.24, 0.16), (0.6, 0.42, 0.26), (0.44, 0.29, 0.17), (0.36, 0.38, 0.42), (0.34, 0.5, 0.36)
GRASS, GRASS_D, TREE, TREE_D, HOUSE, ROOF, SKY = (0.6, 0.72, 0.42), (0.5, 0.64, 0.36), (0.45, 0.63, 0.35), (0.36, 0.54, 0.3), (0.93, 0.87, 0.75), (0.74, 0.42, 0.3), (0.8, 0.9, 0.95)


def channel():
    for s in (-1, 1):
        S.box(f"bank{s}", (s * (HALF + 10.2), 18, -0.55), (20, 44, 1.04), GRASS, bevel=0)
        S.box(f"wall-core{s}", (s * (HALF + 0.12), (NEAR + FAR) / 2, -0.55), (0.2, FAR - NEAR, 1.04), WET, bevel=0)
        for i in range(36):                                  # coping slabs, and three courses of stones on the inner face
            y = NEAR + 0.6 * i + 0.3
            S.box(f"coping{s}{i}", (s * (HALF + 0.14), y, 0.0), (0.3, 0.585, 0.08), COPING if i % 3 else STONE3, bevel=0.014)
            for j in range(3):
                z = -0.04 - 0.11 * (2 * j + 1)
                S.box(f"stone{s}{i}{j}", (s * (HALF + 0.02), y + 0.3 * (j % 2), z), (0.04, 0.59, 0.212), (STONE1, STONE2, STONE3)[(i + 2 * j) % 3], bevel=0.008)
        S.box(f"band{s}", (s * (HALF - 0.006), (NEAR + FAR) / 2, BAND), (0.012, FAR - NEAR, BAND_H), RED, bevel=0)
    S.box("water", (0, (NEAR + FAR) / 2, WATER - 0.02), (2 * HALF, FAR - NEAR, 0.04), BLUE, bevel=0)


def gate():
    for s in (-1, 1):
        S.box(f"gate-post{s}", (s * (HALF + 0.12), GATE_Y, BEAM / 2 - 0.02), (0.13, 0.16, BEAM), OAK_D, bevel=0.012)
    S.box("gate-beam", (0, GATE_Y, BEAM + 0.03), (2 * HALF + 0.62, 0.18, 0.13), OAK_D, bevel=0.012)
    for k in range(5):
        w = 2 * HALF / 5
        S.box(f"gate-board{k}", (-HALF + (k + 0.5) * w, GATE_Y, GATE_LOW + GATE_H / 2), (w - 0.006, 0.05, GATE_H), OAK if k % 2 else (0.55, 0.38, 0.23), bevel=0.006)
    for z in (0.09, GATE_H - 0.09):
        S.box(f"gate-strap{z}", (0, GATE_Y - 0.035, GATE_LOW + z), (2 * HALF - 0.04, 0.02, 0.045), IRON, bevel=0.004)
    for s in (-1, 1):
        S.capsule(f"gate-rope{s}", (s * 0.3, GATE_Y - 0.02, GATE_LOW + GATE_H), (s * 0.3, GATE_Y - 0.02, BEAM), 0.014, IRON)


def garden():
    S.box("path", (-1.55, 18, -0.022), (0.9, 44, 0.012), (0.82, 0.74, 0.58), bevel=0)
    x, y = 3.5, 6.5                                          # the mill house, without a wheel
    S.box("house", (x, y, 0.95), (2.6, 2.4, 1.9), HOUSE, bevel=0.01)
    C.poly("roof-l", [(x - 1.5, y - 1.35, 1.8), (x, y - 1.35, 3.0), (x, y + 1.35, 3.0), (x - 1.5, y + 1.35, 1.8)], ROOF, 0.08)
    C.poly("roof-r", [(x, y - 1.35, 3.0), (x + 1.5, y - 1.35, 1.8), (x + 1.5, y + 1.35, 1.8), (x, y + 1.35, 3.0)], ROOF, 0.08)
    C.poly("gable", [(x - 1.3, y - 1.2, 1.9), (x + 1.3, y - 1.2, 1.9), (x, y - 1.2, 2.94)], HOUSE, 0.02)
    S.box("house-door", (x - 0.55, y - 1.22, 0.55), (0.6, 0.05, 1.1), OAK, bevel=0.01)
    S.box("house-window", (x + 0.5, y - 1.22, 1.15), (0.55, 0.05, 0.55), (0.62, 0.78, 0.84), bevel=0.01)
    for j, (x, y, h, r) in enumerate(((-2.7, 3.6, 1.5, 0.85), (-3.6, 7.5, 1.9, 1.2), (-1.9, 11, 2.0, 1.1), (1.9, 13, 2.0, 1.1), (6.2, 9.5, 2.0, 1.4), (-4.8, 13, 2.2, 1.6), (4.2, 17, 2.4, 1.7))):
        S.cyl(f"tree-trunk{j}", (x, y, h / 2), 0.1 + 0.03 * h, h, OAK_D)
        for k, (dx, dz, f) in enumerate(((0, 0.3, 1.0), (-0.6, -0.1, 0.7), (0.62, 0.0, 0.72), (0.1, 0.8, 0.7))):
            S.sphere(f"tree-top{j}{k}", (x + dx * r, y - 0.1 * k, h + dz * r), (f * r, f * r, 0.8 * f * r), TREE if (j + k) % 2 else TREE_D)
    for k in range(26):
        S.sphere(f"hill{k}", (-19 + 1.6 * k, 38 + (k % 3), 0.2), (1.6, 1.0, 1.0 + 0.4 * (k % 2)), GRASS_D)
    # The channel goes out of sight under trees: no end is seen, and no endless channel either. The theorem promises only a later time.
    for k in range(15):
        x = -2.8 + 0.4 * k
        S.sphere(f"tree-low{k}", (x, 9.6 + 0.25 * (k % 3), 0.95 + 0.12 * (k % 2)), (0.55, 0.5, 0.75), TREE if k % 2 else TREE_D)
        S.sphere(f"tree-high{k}", (x, 10.2, 2.0 + 0.2 * (k % 2)), (0.7, 0.6, 0.9), TREE_D if k % 2 else TREE)
    for j, (x, y) in enumerate(((1.75, 0.05), (-2.3, 0.6), (1.6, 3.4), (-1.05, 3.6), (2.3, 1.7))):     # tufts of grass and ferns
        for k in range(9):
            a, h = 2 * math.pi * k / 9, 0.3 + 0.06 * (k % 3)
            C.tube(f"tuft{j}{k}", [(x, y, 0), (x + 0.1 * math.cos(a), y + 0.1 * math.sin(a), 0.7 * h), (x + 0.24 * math.cos(a), y + 0.24 * math.sin(a), h)], 0.018, TREE if k % 2 else TREE_D, [1, 0.8, 0.15])


def world(name):
    bpy.context.view_layer.update()
    return bpy.data.objects[name].matrix_world.translation.copy()


def boots():
    for o in list(bpy.data.objects):
        if o.name.startswith("tla-toe"):
            bpy.data.objects.remove(o, do_unlink=True)
    for s, key in ((-1, "tla-leg_r"), (1, "tla-leg_l")):
        leg = bpy.data.objects[key]
        F = C.F
        F.rod(f"tla-boot{s}", leg, (0, 0, 0.0), (0, -0.02, -0.17), 0.092, 0.085, BOOT)
        F.blob(f"tla-bootfoot{s}", leg, (0, -0.07, -0.185), (0.1, 0.16, 0.058), BOOT)
        F.ring(f"tla-boottop{s}", leg, (0, 0, -0.005), 0.09, 0.014, BOOT)


def build():
    C.start(False)
    channel()
    gate()
    garden()
    # Tlatoāni on the left bank; the staff stands in the channel close to the wall, its band level with the band on the wall
    root = C.tla((-1.05, 0.1, 0.04), 1.15, facing=16, aim_r=(16, 14, 0), aim_l=(58, 26, 0), tail=55, head_tilt=4)
    boots()
    h = world("tla-hand1")
    root.location.x += -(HALF - 0.09) - h.x
    h = world("tla-hand1")
    staff = Vector((h.x, h.y - 0.045, 0))
    S.cyl("staff", staff + Vector((0, 0, 0.12)), 0.022, 1.3, OAK)
    S.cyl("staff-band", staff + Vector((0, 0, BAND)), 0.026, BAND_H, RED)
    S.sphere("staff-knob", staff + Vector((0, 0, 0.78)), (0.036,) * 3, OAK_D)
    # Mācron on a stone block at the right post, a hand on the crank
    foot = Vector((HALF + 0.52, GATE_Y - 0.42, 0.04))
    S.box("block", foot + Vector((0, 0.02, 0.08)), (0.36, 0.34, 0.16), STONE3, bevel=0.015)
    C.mac(foot + Vector((0, 0, 0.16)), 0.52, facing=-38, aim_r=(98, 8, 0), aim_l=(22, 20, 0), mood="happy")
    m = world("mac-hand_r")
    axle = Vector((HALF + 0.12, GATE_Y - 0.1, m.z + 0.1))
    S.cyl("crank-drum", axle, 0.075, 0.06, IRON).rotation_euler = (math.radians(90), 0, 0)
    pin = axle + Vector((0, -0.05, 0))
    S.capsule("crank-arm", pin, Vector((m.x, pin.y, m.z)), 0.014, IRON)
    S.capsule("crank-grip", Vector((m.x, pin.y, m.z)), m + Vector((0, -0.03, 0)), 0.014, OAK)
    for o in bpy.data.objects:
        if o.name.startswith(("tuft", "tree")):
            o.display.show_shadows = False
    print("hand to staff", round((Vector((h.x, h.y, 0)) - staff).length, 3), "hand z", round(h.z, 3), "crank", [round(v, 2) for v in m], [round(v, 2) for v in axle])
    assert 0.2 < h.z < 0.75, "the hand is on the staff"
    assert WATER < BAND - BAND_H / 2 - 0.1 and BAND + BAND_H / 2 < 0, "the water stands a hand below the band, and the band below the coping"
    assert GATE_LOW > BAND + BAND_H / 2 + 0.1, "the gate is open: it hangs clear above the band"


def measure():
    sc, cam = bpy.context.scene, bpy.context.scene.camera
    deps, o = bpy.context.evaluated_depsgraph_get(), cam.matrix_world.translation

    def px(p):
        v = world_to_camera_view(sc, cam, Vector(p))
        return v.x * S.W, (1 - v.y) * S.H

    def sees(p, name):
        p = Vector(p)
        hit, at, _, _, ob, _ = sc.ray_cast(deps, o, (p - o).normalized())
        return bool(hit and (ob.name == name or (at - p).length < 0.02)) and 0 < px(p)[0] < S.W and 0 < px(p)[1] < 0.97 * S.H

    got = {"before": [], "behind": []}
    for i in range(130):
        y = -1.6 + 0.1 * i
        for s in (-1, 1):
            band, water = (s * (HALF - 0.012), y, BAND), (s * (HALF - 0.013), y, WATER)
            if sees(band, f"band{s}") and sees(water, "water"):
                got["before" if y < GATE_Y else "behind"].append(round(px(water)[1] - px(band)[1], 1))
    print("band and water seen together: before", len(got["before"]), "behind", len(got["behind"]), {k: (max(v), min(v)) for k, v in got.items() if v})
    assert len(got["before"]) > 12 and len(got["behind"]) > 8, "band and water are seen on both sides of the gate"
    assert min(got["before"] + got["behind"]) > 0 and max(got["behind"]) > 8, "in the picture the water is below the band, and the gap can be seen behind the gate too"
    return {"channels": 1, "gates": 1, "staffs": 1, "bandAboveWaterM": round(BAND - WATER, 2), "gapPxBefore": max(got["before"]), "gapPxBehind": max(got["behind"]),
            "px": {"gate": [round(v) for v in px((0, GATE_Y, GATE_LOW))]}, "size_px": [S.W, S.H]}


if __name__ == "__main__":
    os.makedirs(C.OUT, exist_ok=True)
    build()
    C.SKY = SKY
    bpy.context.scene.display.light_direction = Vector((0.35, 0.25, 0.9)).normalized()     # afternoon light from the right: no shadow falls on the gate
    C.shot(NAME, (0.75, -3.0, 1.7), (0.0, 1.1, 0.22), 32)
    got = measure()
    bands = ["band-1", "band1", "staff-band"]
    got["partSeen"] = {k: v["part_seen"] for k, v in exact.layers(C.OUT, NAME, bands, bands, bare=bands).items()}
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump(got, f, indent=1)
    print("ok:blockout", NAME)
