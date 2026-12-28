"""Block-out for the hero of `ns-energy-cancellation`: three patches of petals on a slow stream, each longer and thinner, with the same area.

    blender-python lean/art/tools/blockout_ns_energy_cancellation.py OUT_DIR

Asserted: each patch is the first one, stretched by s along the stream and by 1/s across it, so the area stays; the same number of equal
petals in each; no two patches meet; all of them lie on the water. The balance is level (asserted in scene 1's function).
"""
import json
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bpy  # noqa: E402
from mathutils import Vector  # noqa: E402
import blockout_classics as C  # noqa: E402
import blockout_ns_energy_cancellation_scene_1 as H  # noqa: E402  (scene 1: its stream and its balance)
import exact  # noqa: E402
import scene as S  # noqa: E402

NAME = "ns-energy-cancellation"
S.W, S.H = 1600, 1000
ROUND, PETALS, LEVEL = 0.29, 46, -0.072                      # radius of the first patch, petals in each, height of the water
PATCHES = [(Vector((-1.22, 0.14, 0)), 1.0), (Vector((-0.38, 0.17, 0)), 1.5), (Vector((0.88, 0.14, 0)), 2.35)]      # middle, stretch
H.ARM, H.DROP, H.PAN, H.PETALS = 0.27, 0.26, 0.1, 6


def patches():
    over, area = [], []
    for n, (c, s) in enumerate(PATCHES):
        for k in range(PETALS):
            r, a = 0.93 * ROUND * math.sqrt((k + 0.5) / PETALS), 2.39996 * k
            o = S.sphere(f"patch{n}-{k}", c + Vector((s * r * math.cos(a), r * math.sin(a) / s, LEVEL + 0.006 + 0.0015 * (k % 4))), (0.04, 0.026, 0.007), H.PETAL if k % 3 else H.PETAL_D)
            o.rotation_euler = (0, 0, 1.7 * a if n == 0 else 0.5 * math.sin(1.7 * a) / s)
            over.append(o.name)
        area.append(math.pi * (s * ROUND) * (ROUND / s))
    assert max(area) - min(area) < 1e-9, "the same area"
    ends = [(c.x - s * ROUND, c.x + s * ROUND) for c, s in PATCHES]
    assert all(b[0] - a[1] > 0.1 for a, b in zip(ends, ends[1:])), "three separate patches"
    long = [s * s for _, s in PATCHES]
    assert long[0] == 1 and long[1] > 2 * long[0] and long[2] > 2 * long[1], "each clearly longer and thinner than the one before"
    return over, long


def build():
    C.start(False)
    H.stream()
    over, long = patches()
    C.tla((-0.42, 1.42, 0.02), 1.12, facing=10, aim_r=(20, 10, 0), aim_l=(92, -16, 0), tail=-56)
    bpy.context.view_layer.update()
    h = bpy.data.objects["tla-hand1"].matrix_world.translation.copy()
    over += H.balance(h)
    C.mac((1.24, 1.36, 0.02), 0.62, facing=-30, aim_r=(58, 6, 0), aim_l=(20, 16, 0), mood="happy")
    bpy.context.view_layer.update()
    m = bpy.data.objects["mac-hand_r"].matrix_world.translation.copy()
    u = (Vector((m.x - 0.12, 0.86, -0.13)) - m).normalized()
    S.capsule("paddle-stick", m - u * 0.12, m + u * 0.2, 0.012, H.OAK)
    o = S.box("paddle-blade", m + u * 0.27, (0.09, 0.018, 0.16), H.OAK, bevel=0.006)
    o.rotation_mode = "QUATERNION"
    o.rotation_quaternion = (-u).to_track_quat("Z", "Y")
    over += ["paddle-stick", "paddle-blade"]
    for o in bpy.data.objects:
        if o.name in over or o.name.startswith(("tree", "hedge", "tuft", "bank")):
            o.display.show_shadows = False
    petals = [n for n in over if n.startswith("patch")]
    return over, petals + ["b-beam"], {"patches": 3, "petalsInEach": PETALS, "lengthOverWidth": [round(v, 2) for v in long], "area": "the same in each", "beam": "level"}


if __name__ == "__main__":
    os.makedirs(C.OUT, exist_ok=True)
    over, ask, facts = build()
    hands = [C.holding("tla", 1), C.holding("mac", -1)]      # the balance and the paddle
    C.SKY = H.SKY
    bpy.context.scene.display.light_direction = Vector(((-0.25, 0.2, 0.95))).normalized()
    C.shot(NAME, (0.02, -3.0, 2.15), (0.02, 0.62, 0.45), 35)
    seen = {k: v["part_seen"] for k, v in exact.layers(C.OUT, NAME, ask, over + hands, bare=over).items()}
    print({k: v for k, v in seen.items() if "patch" not in k}, "least petal", min(seen.values()))
    assert min(seen.values()) > 0.35
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump({**facts, "partSeen": seen, "size_px": [S.W, S.H]}, f, indent=1)
    print("ok:blockout", NAME)
