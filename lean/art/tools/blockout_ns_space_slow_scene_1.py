"""Block-out for scene 1 of `ns-space-slow`: a brass balance, honey on the lower pan, one feather on the higher pan.

    blender-python lean/art/tools/blockout_ns_space_slow_scene_1.py OUT_DIR

Asserted: the honey pan is clearly lower; exactly one feather; both pans hang straight down from the ends of the beam.
"""
import json
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bpy  # noqa: E402
from mathutils import Vector  # noqa: E402
import blockout_classics as C  # noqa: E402
import blockout_ns_space_slow as H  # noqa: E402  (the hero: its kitchen, colours and lathe)
import courtyard as K  # noqa: E402
import exact  # noqa: E402
import scene as S  # noqa: E402

NAME = "ns-space-slow-scene-1"
X, Y, POST, ARM, TILT, HANG = 0.1, -0.06, 0.66, 0.36, 13, 0.36     # the balance: place, height, half the beam, degrees, length of the cords
PAN = 0.165
FEATHER, FEATHER_D, BRASS_D = (0.95, 0.94, 0.9), (0.62, 0.64, 0.7), (0.56, 0.41, 0.17)


def balance():
    z = H.TOP
    H.lathe("bal-foot", [(0.15, 0.0), (0.15, 0.02), (0.06, 0.045), (0.022, 0.08)], H.BRASS, (X, Y, z))
    S.cyl("bal-post", (X, Y, z + POST / 2 + 0.03), 0.015, POST - 0.06, H.BRASS)
    S.sphere("bal-knob", (X, Y, z + POST + 0.03), (0.028, 0.028, 0.028), H.BRASS)
    a = math.radians(TILT)
    ends = {s: Vector((X + s * ARM * math.cos(a), Y - 0.02, z + POST + s * ARM * math.sin(a))) for s in (-1, 1)}
    S.capsule("bal-beam", ends[-1], ends[1], 0.014, H.BRASS)
    pans = {}
    for s, e in ends.items():
        S.sphere(f"bal-end{s}", e, (0.022, 0.022, 0.022), BRASS_D)
        p = e - Vector((0, 0, HANG))
        for k in range(3):
            b = math.radians(90 + 120 * k)
            S.capsule(f"bal-cord{s}{k}", e, p + Vector((PAN * 0.97 * math.cos(b), PAN * 0.97 * math.sin(b), 0)), 0.0035, BRASS_D)
        H.lathe(f"bal-pan{s}", [(0.03, -0.035), (0.11, -0.026), (PAN - 0.012, -0.006), (PAN, 0.0), (PAN - 0.01, 0.0), (0.1, -0.018), (0.02, -0.024)], H.BRASS, p)
        pans[s] = p
    return pans


def honey_spoon(p):
    """A big wooden spoon with a round heap of honey; its handle rests on the rim of the pan."""
    c = p + Vector((0.0, -0.02, 0.012))
    S.sphere("bal-spoon", c, (0.098, 0.078, 0.026), H.OAK)
    S.sphere("bal-honey", c + Vector((0, 0, 0.022)), (0.086, 0.067, 0.04), H.HONEY)
    S.sphere("bal-shine", c + Vector((-0.03, -0.045, 0.043)), (0.018, 0.008, 0.009), H.HONEY_L)
    S.capsule("bal-handle", c + Vector((-0.08, -0.01, 0.006)), c + Vector((-0.27, -0.04, 0.075)), 0.0125, H.OAK)


def feather(p):
    """One feather that lies in the pan and curls up over the rim."""
    n = 26
    mid = lambda t: p + Vector((-0.12 + 0.31 * t, -0.05 - 0.02 * t, 0.012 + 0.13 * t ** 2))
    vs = []
    for i in range(n + 1):
        t = i / n
        w = 0.047 * math.sin(math.pi * min(1, max(0, (t - 0.12) / 0.88)) ** 0.8) if t > 0.12 else 0.0
        c = mid(t)
        vs += [c + Vector((-0.25 * w, 0.35 * w, w)), c + Vector((0, -0.004, 0)), c + Vector((0.25 * w, -0.5 * w, -0.62 * w))]
    me = bpy.data.meshes.new("feather")
    me.from_pydata(vs, [], [(3 * i + j, 3 * i + j + 1, 3 * i + j + 4, 3 * i + j + 3) for i in range(n) for j in range(2)])
    o = bpy.data.objects.new("feather", me)
    bpy.context.scene.collection.objects.link(o)
    o.data.materials.append(S.mat(FEATHER))
    m = o.modifiers.new("t", "SOLIDIFY")
    m.thickness = 0.004
    C.tube("bal-quill", [mid(i / 20) + Vector((0, -0.009, 0)) for i in range(20)], 0.0045, FEATHER_D, [1 - 0.6 * i / 19 for i in range(20)])


def build():
    C.start(False)
    H.kitchen()
    S.box("step", (-1.55, 1.5, 0.18), (1.2, 0.46, 0.36), H.OAK_D, bevel=0.012)
    C.tla((-1.38, 1.48, 0.36), 0.97, facing=20, aim_r=(20, 12, 0), aim_l=(20, 12, 0), tail=30, head_tilt=3)
    K.tail_out(-1, 1.3)
    body = bpy.data.objects["tla-body"]
    bpy.ops.mesh.primitive_cone_add(vertices=48, radius1=0.285, radius2=0.12, depth=0.24)
    o = S._finish(bpy.context.active_object, "tla-shawl", H.SHAWL)
    o.parent, o.location, o.scale = body, (0, -0.01, 0.62), (1, 0.86, 1)
    pans = balance()
    honey_spoon(pans[-1])
    feather(pans[1])
    C.mac((0.98, -0.1, H.TOP), 0.48, facing=-36, aim_r=(18, 14, 0), aim_l=(18, 14, 0), mood="happy")
    H.lamp(1.32, 0.14)
    for o in bpy.data.objects:
        if o.name.startswith(("bal-", "feather", "lamp", "shelf", "crock", "bowl", "hook")):
            o.display.show_shadows = False
    assert pans[-1].z < pans[1].z - 0.12 and pans[-1].z - 0.035 > H.TOP + 0.02, "the honey pan is lower and hangs free"
    assert sum(o.name.startswith("feather") for o in bpy.data.objects) == 1
    print("pans", {s: round(p.z - H.TOP, 3) for s, p in pans.items()})
    return [o.name for o in bpy.data.objects if o.name.startswith(("bal-", "feather"))], pans


if __name__ == "__main__":
    S.W, S.H = 1200, 750
    os.makedirs(C.OUT, exist_ok=True)
    over, pans = build()
    C.SKY = H.WALL_D
    bpy.context.scene.display.light_direction = Vector((0.4, 0.2, 0.89)).normalized()
    C.shot(NAME, (0.05, -2.9, 1.5), (0.05, 0.1, 0.98), 36.5)
    seen = {k: v["part_seen"] for k, v in exact.layers(C.OUT, NAME, ["bal-honey", "feather", "bal-beam"], over, bare=over).items()}
    print(seen)
    assert min(seen.values()) > 0.75
    gap = exact.apart(C.OUT, NAME)
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump({"balances": 1, "feathers": 1, "spoonsOfHoney": 1, "honeyPanLowerByM": round(pans[1].z - pans[-1].z, 3), "partSeen": seen, "gapToTheFriends_px": gap, "size_px": [S.W, S.H]}, f, indent=1)
    print("ok:blockout", NAME)
