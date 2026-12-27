"""Block-out for the hero of `ns-plane-global`: a long flat wave tray; the small ripples are gone long before the long waves.

    blender-python lean/art/tools/blockout_ns_plane_global.py OUT_DIR
        # OUT_DIR/ns-plane-global.png (1600x1000) and OUT_DIR/counts.json

The water is computed, not painted: two waves, a long one and a short one, that lose height along the tray like
exp(-c k^2 s), the law of friction for a wave number k. Asserted: the short ripples fall under 1/20 of their first height
before the long wave has lost a third; the water is shallow; the far end of the tray lies outside the picture.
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

NAME = "ns-plane-global"
TOP, HALF, LENGTH = 0.5, 0.42, 9.0              # height of the tray's rim, half its width, its length
LONG, SHORT = 0.9, 0.15                          # the two wave lengths
A_LONG, A_SHORT, DAMP = 0.022, 0.017, 0.0011     # first heights, and the constant c of exp(-c k^2 s)
DEPTH = 0.05
START, DIRECTION = Vector((-1.35, -0.75, 0)), Vector((0.83, 0.56, 0)).normalized()
SIDE = Vector((-DIRECTION.y, DIRECTION.x, 0))
COPPER, COPPER_D, OAK, OAK_D = (0.8, 0.48, 0.3), (0.62, 0.34, 0.2), (0.5, 0.33, 0.19), (0.36, 0.22, 0.13)
RIPPLE, RIPPLE_L, RIPPLE_D = (0.36, 0.68, 0.6), (0.72, 0.88, 0.76), (0.24, 0.53, 0.5)
EDGE = (0.13, 0.27, 0.27)
EVENING, PLANK, PLANK_D, FLOOR, TOWEL = (1.0, 0.82, 0.5), (0.72, 0.52, 0.33), (0.64, 0.45, 0.28), (0.66, 0.5, 0.34), (0.95, 0.74, 0.36)


def amplitude(a0, wave, s):
    k = 2 * math.pi / wave
    return a0 * math.exp(-DAMP * k * k * s)


def height(s):
    return amplitude(A_LONG, LONG, s) * math.cos(2 * math.pi * s / LONG) + amplitude(A_SHORT, SHORT, s) * math.cos(2 * math.pi * s / SHORT)


def at(s, w, z):
    p = START + DIRECTION * s + SIDE * w
    return Vector((p.x, p.y, z))


def tray():
    ang = math.degrees(math.atan2(DIRECTION.y, DIRECTION.x))
    mid = at(LENGTH / 2, 0, 0)
    S.box("tray-bed", (mid.x, mid.y, TOP - 0.12), (LENGTH, 2 * HALF + 0.08, 0.04), COPPER_D, rot=(0, 0, ang), bevel=0.004)
    for w in (-1, 1):
        p = at(LENGTH / 2, w * (HALF + 0.03), TOP - 0.05)
        S.box(f"tray-side{w}", p, (LENGTH, 0.05, 0.14), COPPER, rot=(0, 0, ang), bevel=0.012)
    p = at(-0.02, 0, TOP - 0.05)
    S.box("tray-end", p, (0.05, 2 * HALF + 0.11, 0.14), COPPER, rot=(0, 0, ang), bevel=0.012)
    for i in range(6):                           # trestles
        s = 0.35 + 1.5 * i
        p = at(s, 0, TOP - 0.17)
        S.box(f"trestle{i}", p, (0.1, 2 * HALF + 0.2, 0.07), OAK, rot=(0, 0, ang))
        for w in (-1, 1):
            for d in (-1, 1):
                S.capsule(f"leg{i}{w}{d}", at(s, w * HALF, TOP - 0.2), at(s + 0.16 * d, w * (HALF + 0.05), 0), 0.03, OAK_D)


def water():
    """A height field, shaded by its slope in many small steps as if lit from the side: water, not striped cloth."""
    n, step = int(LENGTH / 0.0125), 0.0125
    z0 = TOP - 0.05
    tones, steps, groups = (RIPPLE_D, RIPPLE, RIPPLE_L), 14, {}
    vs = []
    for i in range(n + 1):
        s = i * step
        z = z0 + height(s)
        vs += [at(s, -HALF, z), at(s, HALF, z)]
    for i in range(n):
        s = (i + 0.5) * step
        slope = (height(s + 0.004) - height(s - 0.004)) / 0.008
        t = 1 - math.tanh(2.2 * slope)                       # 0 dark, 1 middle, 2 light
        t = round(t / 2 * steps) / steps * 2
        a, b, f = (tones[0], tones[1], t) if t <= 1 else (tones[1], tones[2], t - 1)
        c = tuple(round(x + (y - x) * f, 4) for x, y in zip(a, b))
        groups.setdefault(c, []).append((2 * i, 2 * i + 2, 2 * i + 3, 2 * i + 1))
    me = bpy.data.meshes.new("water")                        # one object with many colours: no outline runs between the steps
    me.from_pydata(vs, [], [f for faces in groups.values() for f in faces])
    for c in groups:
        me.materials.append(S.mat(c))
    me.polygons.foreach_set("material_index", [k for k, faces in enumerate(groups.values()) for _ in faces])
    me.polygons.foreach_set("use_smooth", [True] * len(me.polygons))
    bpy.context.scene.collection.objects.link(bpy.data.objects.new("water", me))
    # a thin dark line where the water meets the copper, so that the layer looks drawn
    for w in (-1, 1):
        C.tube(f"water-edge{w}", [at(i * 0.02, w * (HALF - 0.003), z0 + height(i * 0.02) + 0.002) for i in range(int(LENGTH / 0.02))], 0.0045, EDGE)
    C.tube("water-edge0", [at(0.006, -HALF + 0.003, z0 + height(0) + 0.002), at(0.006, HALF - 0.003, z0 + height(0) + 0.002)], 0.0045, EDGE)


def room():
    S.box("floor", (0, 3, -0.02), (18, 16, 0.02), FLOOR, bevel=0)
    for k in range(-16, 17):
        S.box(f"floorgap{k}", (k * 0.4, 3, -0.008), (0.014, 16, 0.006), PLANK_D, bevel=0)
    wy = 5.6
    for k in range(-16, 17):
        S.box(f"plank{k}", (k * 0.45, wy, 1.6), (0.44, 0.05, 3.4), PLANK if k % 2 else PLANK_D, bevel=0.008)
    for j, x in enumerate((-2.6, -0.2, 2.2)):        # three windows with the low sun
        S.box(f"frame{j}", (x, wy - 0.05, 1.75), (1.7, 0.08, 1.5), OAK_D)
        for s in (-1, 1):
            S.box(f"pane{j}{s}", (x + s * 0.4, wy - 0.1, 1.78), (0.7, 0.02, 1.3), EVENING, bevel=0)
            for k in range(3):
                S.sphere(f"tree{j}{s}{k}", (x + s * 0.4 + 0.22 * (k - 1), wy - 0.11, 1.26 + 0.05 * (k % 2)), (0.13, 0.008, 0.12), (0.62, 0.62, 0.34))
    S.box("shelf", (-1.9, 5.2, 0.75), (2.4, 0.4, 0.06), OAK)
    for x in (-2.9, -0.9):
        S.box(f"shelf-leg{x}", (x, 5.2, 0.36), (0.08, 0.3, 0.72), OAK_D)
    for j, (x, r, h) in enumerate(((-2.7, 0.16, 0.24), (-1.9, 0.13, 0.2), (-1.2, 0.17, 0.26))):
        plant(f"pot{j}", x, 5.15, 0.78, r, h)
    plant("floorpot", -2.35, 1.6, 0, 0.26, 0.38)
    C.basket("basket", 2.6, 0.2, 0.0, 0.2, 0.28)


def plant(name, x, y, z, r, h):
    S.pot(name, x, y, z, r, h)
    for k in range(12):
        a, b = 2 * math.pi * k / 12, 0.8 + 0.2 * math.cos(5 * k)
        p = lambda t, q: (x + 1.7 * r * t * math.cos(a), y + 1.7 * r * t * math.sin(a), z + h + q * b * r * 4)
        C.tube(f"{name}leaf{k}", [p(0.1, 0), p(0.5, 0.36), p(1.0, 0.42), p(1.35, 0.28)], 0.12 * r, C.GREEN if k % 2 else C.GREEN_D, [0.8, 1, 0.7, 0.15])


def world(name):
    bpy.context.view_layer.update()
    return bpy.data.objects[name].matrix_world.translation.copy()


def comb(at_hand, ang):
    """A wooden comb with wide and narrow teeth, at rest in the hand."""
    parts = [S.box("comb-back", (0, 0, 0), (0.34, 0.03, 0.06), OAK_D, bevel=0.01)]
    x, k = -0.155, 0
    while x < 0.16:
        parts.append(S.box(f"tooth{k}", (x, 0, -0.07), (0.022 if x < 0 else 0.009, 0.02, 0.09), OAK_D, bevel=0.002))
        x += 0.052 if x < 0 else 0.021
        k += 1
    root = bpy.data.objects.new("comb", None)
    bpy.context.scene.collection.objects.link(root)
    for o in parts:
        o.parent = root
    root.scale = (1.3,) * 3
    root.location, root.rotation_euler = at_hand, (0, math.radians(-8), math.radians(ang))


def hull(p, ang):
    """A cork boat with a pointed bow, a flat stern and a raised edge."""
    half = [(0.36, 0.0), (0.27, 0.075), (0.14, 0.135), (-0.02, 0.155), (-0.16, 0.14), (-0.24, 0.105)]
    ring = half + [(x, -y) for x, y in reversed(half[1:])]
    a = math.radians(ang)
    turn = lambda x, y, z, f: (p.x + f * (x * math.cos(a) - y * math.sin(a)), p.y + f * (x * math.sin(a) + y * math.cos(a)), p.z + z)
    n = len(ring)
    vs = [turn(x, y, z, f) for z, f in ((-0.02, 0.72), (0.1, 1.0), (0.1, 0.86), (0.065, 0.84)) for x, y in ring]
    faces = [(j * n + i, j * n + (i + 1) % n, (j + 1) * n + (i + 1) % n, (j + 1) * n + i) for j in range(3) for i in range(n)]
    me = bpy.data.meshes.new("boat")
    me.from_pydata(vs, [], faces + [tuple(range(n - 1, -1, -1))])
    o = bpy.data.objects.new("boat", me)
    bpy.context.scene.collection.objects.link(o)
    o.data.materials.append(S.mat((0.8, 0.58, 0.36)))
    C.poly("deck", [turn(x, y, 0.066, 0.845) for x, y in ring], (0.93, 0.78, 0.56))


def check():
    s = next(i * 0.01 for i in range(2000) if amplitude(A_SHORT, SHORT, i * 0.01) < A_SHORT / 20)
    left = amplitude(A_LONG, LONG, s) / A_LONG
    assert left > 2 / 3, "the small ripples are gone before the long wave has lost a third"
    assert A_LONG + A_SHORT < DEPTH and DEPTH < 0.07, "shallow, and the bed stays covered"
    return round(s, 2), round(left, 3)


def build():
    gone, left = check()
    C.start(False)
    room()
    tray()
    water()
    # Mācron in a cork boat on a crest of the calm part
    crest = LONG * 3
    assert crest > gone, "the boat is where only the long wave is left"
    p = at(crest, 0.02, TOP - 0.05 + height(crest))
    ang = math.degrees(math.atan2(DIRECTION.y, DIRECTION.x))
    hull(p, ang)
    C.mac(p + Vector((0, 0, 0.085)), 0.46, facing=-28, aim_r=(16, 12, 0), aim_l=(16, 12, 0), mood="happy")
    # Tlatoāni at the near end, behind the tray, a towel over one shoulder, the comb at rest
    q = at(0.72, HALF + 0.42, 0)
    C.tla(q, 1.2, facing=14, aim_r=(106, 34, 0), aim_l=(40, 14, 0), tail=48, head_turn=12)
    comb(world("tla-hand-1") + Vector((-0.02, -0.06, 0.0)), 6)      # held clear above the rim, teeth down, at rest
    body = bpy.data.objects["tla-body"]
    for k, (y, z, t) in enumerate(((-0.215, 0.53, 14), (-0.03, 0.735, 88), (0.15, 0.54, 166))):
        o = S.box(f"tla-towel{k}", (0, 0, 0), (0.14, 0.025, 0.38 if k != 1 else 0.34), TOWEL, bevel=0.008)
        o.parent, o.location, o.rotation_euler = body, (0.13, y, z), (math.radians(-t if k != 1 else 90), 0, 0)
    return gone, left, crest


def measure(gone, left, crest):
    sc, cam = bpy.context.scene, bpy.context.scene.camera
    px = lambda p: [round(world_to_camera_view(sc, cam, p).x * S.W), round((1 - world_to_camera_view(sc, cam, p).y) * S.H)]
    near, end, boat, fade = px(at(0, 0, TOP)), px(at(LENGTH, 0, TOP)), px(at(crest, 0, TOP)), px(at(gone, 0, TOP))
    assert end[0] > S.W + 40, "the tray leaves the picture"
    assert 0 < near[0] < S.W and 0 < near[1] < S.H, "its near end is seen"
    assert near[0] < fade[0] < boat[0] < S.W, "ripples, then calm, then the boat"
    return {"trays": 1, "boats": 1, "combs": 1, "waveLengths": [LONG, SHORT], "shortGoneAt": gone, "longLeftThere": left, "boatAt": crest,
            "px": {"nearEnd": near, "ripplesGone": fade, "boat": boat, "farEnd": end}, "size_px": [S.W, S.H]}


if __name__ == "__main__":
    os.makedirs(C.OUT, exist_ok=True)
    facts = build()
    bpy.context.scene.display.light_direction = Vector((0.42, 0.12, 0.9)).normalized()      # high enough that no shadow breaks up on the far rim; the low sun is painted
    C.shot(NAME, (-0.05, -3.7, 2.65), (-0.18, 0.5, 0.6), 35)
    got = measure(*facts)
    # the waves are the theorem: the water is an exact layer, and the bare layout has an empty, dry tray
    water_parts = ["water", "water-edge-1", "water-edge0", "water-edge1"]
    got["partSeen"] = {k: v["part_seen"] for k, v in exact.layers(C.OUT, NAME, ["water"], water_parts, bare=water_parts).items()}
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump(got, f, indent=1)
    print(json.dumps(got))
    print("ok:blockout", NAME)
