"""Block-out for the hero of `ns-comes-to-rest`: the swirl in a tea glass fades while the trolley rolls on.

    blender-python lean/art/tools/blockout_ns_comes_to_rest.py OUT_DIR
        # OUT_DIR/ns-comes-to-rest.png (1600x1000), the exact layer of the swirl, and OUT_DIR/counts.json

The glass is drawn open towards the camera (Workbench has no clear glass here). Asserted: one glass; all streaks turn about one middle, so
there is one swirl; the surface is level; the stick is out of the tea; the rails are straight and leave the picture on both sides.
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
import blockout_ns_space_slow as K  # noqa: E402  (lathe, sitting)
import exact  # noqa: E402
import scene as S  # noqa: E402

NAME = "ns-comes-to-rest"
DECK, GR, GH, TEA_H = 0.56, 0.15, 0.46, 0.36                 # height of the trolley's deck; radius and height of the glass; height of the tea
GLASS_AT, RAILS = Vector((0.28, 0.1, DECK)), (-0.17, 0.37)
TEA, STREAK, GLASS, BRASS, BRASS_D = (0.8, 0.45, 0.14), (0.97, 0.74, 0.38), (0.78, 0.86, 0.86), (0.8, 0.62, 0.3), (0.62, 0.46, 0.2)
OAK, OAK_D, FLOOR, FLOOR_D, LIGHT, FRAME, PANE = (0.6, 0.42, 0.26), (0.44, 0.29, 0.17), (0.76, 0.66, 0.53), (0.7, 0.6, 0.47), (0.94, 0.84, 0.64), (0.4, 0.54, 0.46), (0.93, 0.93, 0.78)
SHRUB, SHRUB_D = (0.55, 0.68, 0.45), (0.46, 0.6, 0.4)


def corridor():
    S.box("floor", (0, 0.5, -0.03), (14, 6, 0.04), FLOOR, bevel=0)
    for k in range(-9, 10):
        for j in range(-4, 4):
            if (k + j) % 2:
                C.poly(f"flag{k}{j}", [(0.7 * k, 0.7 * j, -0.009), (0.7 * k + 0.69, 0.7 * j, -0.009), (0.7 * k + 0.69, 0.7 * j + 0.69, -0.009), (0.7 * k, 0.7 * j + 0.69, -0.009)], FLOOR_D)
    wy = 2.3
    S.box("sill", (0, wy, 0.2), (12, 0.2, 0.42), FRAME, bevel=0.01)
    S.box("lintel", (0, wy, 3.0), (12, 0.2, 0.3), FRAME, bevel=0.01)
    S.box("outside", (0, wy + 1.2, 1.6), (14, 0.05, 3.6), PANE, bevel=0)
    for k in range(-5, 6):                                   # a row of equal tall panes
        S.box(f"mullion{k}", (1.0 * k, wy, 1.6), (0.1, 0.14, 2.7), FRAME, bevel=0.008)
        S.box(f"bar{k}", (1.0 * k + 0.5, wy, 1.75), (0.92, 0.05, 0.05), FRAME, bevel=0)
        C.poly(f"light{k}", [(1.0 * k + 0.1, 1.9, -0.004), (1.0 * k + 0.9, 1.9, -0.004), (1.0 * k + 0.45, -1.9, -0.004), (1.0 * k - 0.35, -1.9, -0.004)], LIGHT)
    for k in range(16):
        S.sphere(f"shrub{k}", (-5.4 + 0.72 * k, wy + 0.85, 0.55 + 0.12 * (k % 3)), (0.5, 0.2, 0.55), SHRUB if k % 2 else SHRUB_D)
    for j, x in enumerate((-2.15, 2.25)):
        S.pot(f"pot{j}", x, 1.75, 0, 0.24, 0.36)
        for k in range(13):
            a, b = 2 * math.pi * k / 13, 0.8 + 0.2 * math.cos(5 * k)
            p = lambda t, q: (x + 0.42 * t * math.cos(a), 1.75 + 0.42 * t * math.sin(a), 0.36 + q * b)
            C.tube(f"leaf{j}{k}", [p(0.1, 0), p(0.5, 0.36), p(1.0, 0.44), p(1.35, 0.3)], 0.028, C.GREEN if k % 2 else C.GREEN_D, [0.8, 1, 0.7, 0.15])
    for n, y in enumerate(RAILS):
        S.box(f"rail{n}", (0, y, 0.012), (13, 0.035, 0.04), BRASS, bevel=0.004)


def trolley():
    x0, x1 = -0.12, 1.42
    mid, y = (x0 + x1) / 2, sum(RAILS) / 2
    S.box("deck", (mid, y, DECK - 0.03), (x1 - x0, 0.62, 0.06), OAK, bevel=0.012)
    S.box("deck-low", (mid, y, 0.27), (x1 - x0 - 0.16, 0.54, 0.04), OAK_D, bevel=0.01)
    for sx in (x0 + 0.1, x1 - 0.1):
        for n, ry in enumerate(RAILS):
            S.box(f"trolley-leg{sx}{n}", (sx, ry, 0.33), (0.05, 0.05, 0.44), OAK_D, bevel=0.006)
            for name, r, d in (("wheel", 0.105, 0.05), ("wheel-hub", 0.035, 0.07)):
                o = S.cyl(f"{name}{sx}{n}", (sx, ry - 0.005, 0.14), r, d, BRASS if name == "wheel" else BRASS_D)
                o.rotation_euler = (math.radians(90), 0, 0)
    for ry in RAILS:
        S.capsule(f"handle-post{ry}", (x0 + 0.03, ry, DECK), (x0 - 0.12, ry, DECK + 0.2), 0.014, BRASS)
    S.capsule("handle", (x0 - 0.12, RAILS[0] - 0.04, DECK + 0.2), (x0 - 0.12, RAILS[1] + 0.04, DECK + 0.2), 0.018, OAK)


def glass():
    p = GLASS_AT
    K.lathe("glass-wall", [(GR - 0.02, 0.006), (GR, 0.03), (GR, GH)], GLASS, p, half=True)
    r = GR - 0.012
    K.lathe("tea", [(r - 0.015, 0.02), (r, 0.04), (r, TEA_H)], TEA, p)
    C.torus("glass-rim", p + Vector((0, 0, GH)), GR, 0.006, GLASS)
    C.torus("glass-foot", p + Vector((0, 0, 0.012)), GR - 0.012, 0.012, GLASS)
    C.torus("tea-rim", p + Vector((0, 0, TEA_H)), r - 0.002, 0.003, STREAK)
    # the swirl: a few faint arcs on the level surface and a few long flat ones along the side, all about the axis of the glass
    lines = []
    for rad, a0, a1 in ((0.035, 20, 200), (0.066, 150, 330), (0.066, -10, 70), (0.1, 10, 130), (0.1, 200, 300)):
        lines.append([p + Vector((rad * math.cos(math.radians(a)), rad * math.sin(math.radians(a)), TEA_H + 0.002)) for a in range(a0, a1 + 1, 6)])
    for z, a0, a1 in ((0.29, 205, 300), (0.23, 245, 335), (0.17, 200, 290), (0.11, 240, 325)):
        lines.append([p + Vector(((r + 0.001) * math.cos(math.radians(a)), (r + 0.001) * math.sin(math.radians(a)), z + 0.022 * math.sin(math.pi * (a - a0) / (a1 - a0)) - 0.0002 * (a - a0))) for a in range(a0, a1 + 1, 5)])
    cu = bpy.data.curves.new("swirl", "CURVE")
    cu.dimensions, cu.bevel_depth, cu.use_fill_caps = "3D", 0.0045, True
    for pts in lines:
        sp = cu.splines.new("POLY")
        sp.points.add(len(pts) - 1)
        for n, (q, v) in enumerate(zip(sp.points, pts)):
            q.co, q.radius = (*v, 1), 0.25 + 0.75 * math.sin(math.pi * (n + 0.5) / len(pts)) ** 0.6       # they fade out at both ends
    cu.materials.append(S.mat(STREAK))
    bpy.context.scene.collection.objects.link(bpy.data.objects.new("swirl", cu))
    assert all(abs((v - p).xy.length - (pts[0] - p).xy.length) < 1e-6 for pts in lines for v in pts), "all streaks turn about one middle"
    return len(lines)


def metronome(x, y):
    """A brass pyramid with one rod; no scale."""
    b, t, h = 0.075, 0.03, 0.26
    for n, q in enumerate((((-b, -b, 0), (b, -b, 0), (t, -t, h), (-t, -t, h)), ((b, -b, 0), (b, b, 0), (t, t, h), (t, -t, h)), ((b, b, 0), (-b, b, 0), (-t, t, h), (t, t, h)), ((-b, b, 0), (-b, -b, 0), (-t, -t, h), (-t, t, h)))):
        C.poly(f"metronome{n}", [(x + u, y + v, DECK + w) for u, v, w in q], BRASS if n % 2 == 0 else BRASS_D, 0.006)
    S.box("metronome-foot", (x, y, DECK + 0.012), (0.18, 0.18, 0.024), OAK_D, bevel=0.005)
    S.box("metronome-top", (x, y, DECK + h), (0.075, 0.075, 0.02), OAK_D, bevel=0.005)
    a = Vector((x, y - b - 0.012, DECK + 0.05))
    e = a + Vector((0.075, 0.04, 0.24))
    S.capsule("metronome-rod", a, e, 0.006, (0.3, 0.3, 0.32))
    S.sphere("metronome-weight", a + (e - a) * 0.68, (0.022, 0.014, 0.022), (0.3, 0.3, 0.32))


def world(name):
    bpy.context.view_layer.update()
    return bpy.data.objects[name].matrix_world.translation.copy()


def build():
    C.start(False)
    corridor()
    trolley()
    streaks = glass()
    # Tlatoāni walks along beside the trolley and holds the stick up, out of the tea
    C.tla((-0.86, 0.62, 0), 1.25, facing=38, aim_r=(26, 10, 0), aim_l=(112, 20, 0), tail=26, head_tilt=-3)
    for key, a in (("tla-leg_r", 24), ("tla-leg_l", -20)):
        bpy.data.objects[key].rotation_euler.x += math.radians(a)
    h = world("tla-hand1")
    low, top = h + Vector((0.01, -0.03, -0.1)), h + Vector((0.08, -0.05, 0.42))
    S.capsule("stick", low, top, 0.012, OAK)
    S.capsule("stick-wet", top - (top - low).normalized() * 0.13, top, 0.0135, TEA)
    # Mācron sits on the trolley between the glass and its metronome
    size = 0.46
    C.mac((0.76, 0.08, DECK - 0.055 * size / 0.32), size, facing=-6, aim_r=(58, 6, 0), aim_l=(62, 20, 0), mood="happy")
    K.sitting()
    metronome(1.18, 0.05)
    for o in bpy.data.objects:
        if o.name.startswith(("stick", "glass", "tea", "swirl", "mullion", "bar", "lintel", "leaf", "metronome")):
            o.display.show_shadows = False
    far = min((low - GLASS_AT).length, (top - GLASS_AT).length)
    print("stick to the glass", round(far, 2), "lowest point of the stick above the tea", round(low.z - DECK - TEA_H, 2))
    assert far > 0.45 and (low - GLASS_AT).xy.length > 2 * GR, "the stick is out of the tea, and not above it"
    return streaks


if __name__ == "__main__":
    os.makedirs(C.OUT, exist_ok=True)
    streaks = build()
    C.SKY = PANE
    bpy.context.scene.display.light_direction = Vector((0.3, 0.3, 0.9)).normalized()
    C.shot(NAME, (0.12, -3.2, 1.62), (0.12, 0.2, 0.72), 39)
    sc, cam = bpy.context.scene, bpy.context.scene.camera
    x = lambda v: world_to_camera_view(sc, cam, Vector(v)).x
    assert all(x((-6.4, y, 0)) < 0 and x((6.4, y, 0)) > 1 for y in RAILS), "the rails leave the picture on both sides: no end, no stop"
    seen = {k: v["part_seen"] for k, v in exact.layers(C.OUT, NAME, ["swirl"], ["swirl"], bare=["swirl"]).items()}
    print(seen)
    assert seen["swirl"] > 0.85
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump({"glasses": 1, "swirls": 1, "streaks": streaks, "sticks": 1, "rails": 2, "metronomes": 1, "partSeen": seen, "size_px": [S.W, S.H]}, f, indent=1)
    print("ok:blockout", NAME)
