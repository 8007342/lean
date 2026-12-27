"""Block-out for the hero of `ns-film-backwards`: a strip with three pictures of one wave, and the middle one on the wall.

    blender-python lean/art/tools/blockout_ns_film_backwards.py OUT_DIR
        # OUT_DIR/ns-film-backwards.png (1600x1000), the exact layer of the waves, and OUT_DIR/counts.json

The wave is a plain sine: it looks the same from the left and from the right, so nothing shows which way the film runs. The three pictures
have the same wave, moved by the same small step; the wall shows the middle one, so it is no hint either. Both are asserted.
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

NAME = "ns-film-backwards"
STEP, WAVES = 50, 1.5                                        # degrees between two pictures; wave lengths in one picture
WALL_AT, WW, WH = Vector((0.98, 2.5, 1.42)), 1.9, 1.12       # the picture on the wall: middle, width, height
FW, FH, GAP = 0.185, 0.14, 0.018                             # one picture on the strip
TABLE = 0.55
DARK, DARK_D, FLOOR, CREAM, WAVE, WAVE_L, FILM, SILVER, SILVER_D = (0.3, 0.32, 0.37), (0.26, 0.28, 0.33), (0.27, 0.25, 0.27), (0.97, 0.94, 0.84), (0.42, 0.52, 0.62), (0.26, 0.34, 0.44), (0.17, 0.18, 0.21), (0.72, 0.75, 0.78), (0.52, 0.55, 0.6)
OAK, OAK_D, COAT, BRASS, GLOW, FRAME = (0.5, 0.36, 0.25), (0.36, 0.25, 0.18), (0.5, 0.53, 0.58), (0.76, 0.6, 0.32), (1.0, 0.93, 0.7), (0.4, 0.42, 0.47)


def profile(u, phase):
    """Height of the water (part of the picture's height) at u in 0..1."""
    return 0.44 + 0.17 * math.sin(2 * math.pi * WAVES * u + math.radians(phase))


def wave(name, at, right, up, w, h, phase, lift):
    """The water of one picture, drawn as one sheet with a dark line along its surface. at: middle of the picture."""
    n = 90
    top = [at + right * (w * (i / n - 0.5)) + up * (h * (profile(i / n, phase) - 0.5)) + lift for i in range(n + 1)]
    low = [at + right * (w * (i / n - 0.5)) - up * (h * 0.5) + lift for i in range(n + 1)]
    me = bpy.data.meshes.new(name)
    me.from_pydata([v for p in zip(top, low) for v in p], [], [(2 * i, 2 * i + 1, 2 * i + 3, 2 * i + 2) for i in range(n)])
    o = bpy.data.objects.new(name, me)
    bpy.context.scene.collection.objects.link(o)
    o.data.materials.append(S.mat(WAVE))
    C.tube(name + "-line", [p + lift for p in top[::3]], 0.012 * h, WAVE_L)
    return [name, name + "-line"]


def room():
    S.box("floor", (0, 1, -0.03), (12, 9, 0.04), FLOOR, bevel=0)
    for k in range(-14, 15):
        S.box(f"plank{k}", (0.42 * k, 2.6, 1.6), (0.41, 0.05, 3.4), DARK if k % 2 else DARK_D, bevel=0.005)
    S.box("wall-white", WALL_AT + Vector((0, 0.02, 0)), (WW + 0.5, 0.03, WH + 0.42), SILVER_D, bevel=0)
    S.box("wall-picture", WALL_AT, (WW, 0.02, WH), CREAM, bevel=0)
    S.box("bench", (-1.75, 2.05, 0.4), (1.5, 0.4, 0.06), OAK_D)                    # an empty bench
    for x in (-2.35, -1.15):
        S.box(f"bench-leg{x}", (x, 2.05, 0.19), (0.08, 0.32, 0.38), OAK_D)
    S.box("shelf", (-1.7, 2.45, 1.95), (1.4, 0.26, 0.04), OAK_D)
    for k in range(4):                                       # closed cans on a shelf
        S.cyl(f"can{k}", (-2.15 + 0.3 * k, 2.42, 1.995 + 0.025), 0.12, 0.05, SILVER if k % 2 else SILVER_D)
        if k in (1, 2):
            S.cyl(f"can-up{k}", (-2.15 + 0.3 * k, 2.42, 2.075), 0.12, 0.05, SILVER_D if k % 2 else SILVER)


def lantern(x, y):
    """A tin box with a chimney, a lens towards the wall, and one crank at its right side. Returns the axle of the crank."""
    d = Vector((WALL_AT.x - x, WALL_AT.y - y, 0)).normalized()
    ang = math.degrees(math.atan2(d.y, d.x)) - 90
    side = Vector((d.y, -d.x, 0))
    p = Vector((x, y, TABLE))
    S.box("table", (0.32, y, TABLE - 0.03), (1.25, 0.6, 0.06), OAK)
    for tx in (-0.22, 0.86):
        for ty in (-0.22, 0.22):
            S.box(f"table-leg{tx}{ty}", (tx, y + ty, (TABLE - 0.06) / 2), (0.07, 0.07, TABLE - 0.06), OAK_D)
    S.box("lantern", p + Vector((0, 0, 0.17)), (0.26, 0.34, 0.3), SILVER_D, rot=(0, 0, ang), bevel=0.014)
    S.box("lantern-foot", p + Vector((0, 0, 0.012)), (0.3, 0.38, 0.024), OAK_D, rot=(0, 0, ang), bevel=0.004)
    S.box("lantern-door", p - d * 0.172 + Vector((0, 0, 0.17)), (0.17, 0.012, 0.2), SILVER, rot=(0, 0, ang), bevel=0.004)
    S.sphere("lantern-knob", p - d * 0.185 + side * 0.055 + Vector((0, 0, 0.17)), (0.012,) * 3, BRASS)
    S.cyl("chimney", p + Vector((0, 0, 0.38)), 0.05, 0.14, SILVER_D)
    S.cyl("chimney-hat", p + Vector((0, 0, 0.46)), 0.075, 0.025, SILVER)
    q = d.to_track_quat("Z", "Y").to_euler()
    for name, a, r, ln, c in (("lens-tube", 0.23, 0.065, 0.14, BRASS), ("lens-ring", 0.31, 0.075, 0.03, SILVER), ("lens", 0.326, 0.055, 0.01, GLOW)):
        S.cyl(name, p + d * a + Vector((0, 0, 0.19)), r, ln, c).rotation_euler = q
    axle = p + side * 0.14 + Vector((0, 0, 0.2))
    S.cyl("crank-hub", axle, 0.03, 0.04, BRASS).rotation_euler = side.to_track_quat("Z", "Y").to_euler()
    return axle, side


def world(name):
    bpy.context.view_layer.update()
    return bpy.data.objects[name].matrix_world.translation.copy()


def build():
    C.start(False)
    room()
    over = wave("wave-wall", WALL_AT + Vector((0, -0.012, 0)), Vector((1, 0, 0)), Vector((0, 0, 1)), WW, WH, STEP, Vector((0, -0.004, 0)))
    axle, side = lantern(-0.02, 0.3)
    # Mācron on the table turns the crank
    C.mac((0.52, 0.2, TABLE), 0.44, facing=-32, aim_r=(84, 4, 0), aim_l=(22, 20, 0), mood="happy")
    m = world("mac-hand_r")
    out = axle + side * 0.04
    S.capsule("crank-arm", out, Vector((out.x + 0.01, out.y - 0.02, m.z)), 0.01, BRASS)
    S.capsule("crank-grip", Vector((out.x + 0.01, out.y - 0.02, m.z)), m, 0.011, OAK)
    # Tlatoāni holds the strip in both hands
    C.tla((-0.94, 0.05, 0), 1.28, facing=16, aim_r=(80, -2, 0), aim_l=(80, -2, 0), tail=-45, head_turn=10)
    body = bpy.data.objects["tla-body"]
    bpy.ops.mesh.primitive_cone_add(vertices=48, radius1=0.285, radius2=0.14, depth=0.56)            # a long grey coat, collar up
    o = S._finish(bpy.context.active_object, "tla-coat", COAT)
    o.parent, o.location, o.scale = body, (0, 0.0, 0.46), (1, 0.87, 1)
    for o in list(bpy.data.objects):                         # the coat covers the hem of the tunic
        if o.name.startswith(("tla-step", "tla-hem2")):
            bpy.data.objects.remove(o, do_unlink=True)
    o = C.torus("tla-collar2", (0, 0, 0), 0.15, 0.045, COAT, rot=(8, 0, 0))
    o.parent, o.location = body, (0, 0.0, 0.74)
    a, b = world("tla-hand-1"), world("tla-hand1")
    right = (b - a).normalized()
    away = Vector((right.y, -right.x, 0)).normalized()       # towards the camera
    up = Vector((0, 0, 1))
    mid = (a + b) / 2 + away * 0.055 + Vector((0, 0, 0.03))
    ang = math.degrees(math.atan2(right.y, right.x))
    length = 3 * FW + 4 * GAP
    S.box("strip", mid, (length, 0.008, FH + 0.07), FILM, rot=(0, 0, ang), bevel=0)
    n = 13
    for k in range(n):                                       # holes along both edges
        for s in (-1, 1):
            S.box(f"hole{k}{s}", mid + right * (length * ((k + 0.5) / n - 0.5)) + up * (s * (FH / 2 + 0.018)) + away * 0.002, (0.02, 0.008, 0.013), CREAM, rot=(0, 0, ang), bevel=0)
    phases = []
    for k in range(3):
        at = mid + right * ((k - 1) * (FW + GAP)) + away * 0.003
        S.box(f"frame{k}", at, (FW, 0.008, FH), CREAM, rot=(0, 0, ang), bevel=0)
        phases.append(k * STEP)
        over += wave(f"wave{k}", at + away * 0.0045, right, up, FW, FH, k * STEP, away * 0.001)
    for o in bpy.data.objects:
        if o.name.startswith(("strip", "hole", "frame", "wave", "wall", "can", "shelf", "crank")):
            o.display.show_shadows = False
    print("hands apart", round((b - a).length, 2), "strip", round(length, 2))
    assert (b - a).length < length + 0.06, "the strip reaches from hand to hand"
    assert phases[1] - phases[0] == phases[2] - phases[1] == STEP and 0 < STEP < 90, "the same wave, moved by the same small step"
    # a sine looks the same in a mirror: for each phase there is another one that is its mirror picture
    us = [i / 100 for i in range(101)]
    f = [profile(u, STEP) for u in us]
    mirror = min(max(abs(profile(1 - u, p) - y) for u, y in zip(us, f)) for p in range(360))
    assert mirror < 0.004, "the wave on the wall has no front and no back"
    # what touches an exact thing is exact too: the whole strip, and the cream picture on the wall inside its plain frame
    over += ["wall-picture", "strip"] + [f"frame{k}" for k in range(3)] + [f"hole{k}{s}" for k in range(n) for s in (-1, 1)]
    return over


if __name__ == "__main__":
    os.makedirs(C.OUT, exist_ok=True)
    over = build()
    C.SKY = DARK_D
    bpy.context.scene.display.light_direction = Vector((0.25, 0.3, 0.92)).normalized()
    C.shot(NAME, (0.0, -3.2, 1.6), (-0.02, 0.3, 0.95), 36)
    things = ["wave-wall", "wave0", "wave1", "wave2"]
    seen = {k: v["part_seen"] for k, v in exact.layers(C.OUT, NAME, things, over, bare=over).items()}
    print(seen)
    assert min(seen.values()) > 0.8
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump({"picturesOnTheStrip": 3, "stepDegrees": STEP, "wavesInOnePicture": WAVES, "wallShowsPicture": 2, "lanterns": 1, "cranks": 1, "partSeen": seen, "size_px": [S.W, S.H]}, f, indent=1)
    print("ok:blockout", NAME)
