"""Block-out for the hero of `ns-square-blowup`: a vine that gets steeper all the way and leaves the picture before it reaches the pole.

    blender-python lean/art/tools/blockout_ns_square_blowup.py OUT_DIR

The vine has the height a / (1 - t), the solution of u' = u^2; the pole stands at t = 1. Asserted: each piece is steeper than the one before;
the vine is still rising where it leaves the picture; it does not touch the pole; the measuring stick is shorter than the vine.
"""
import json
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bpy  # noqa: E402
from mathutils import Vector  # noqa: E402
import blockout_classics as C  # noqa: E402
import blockout_ns_square_blowup_scene_1 as H  # noqa: E402  (scene 1: its corner and its vine)
import exact  # noqa: E402
import scene as S  # noqa: E402

NAME = "ns-square-blowup"
S.W, S.H = 1600, 1000
STICK, NOTCH, TIN, TIN_D = (0.8, 0.62, 0.38), (0.4, 0.26, 0.15), (0.3, 0.6, 0.62), (0.18, 0.42, 0.45)
H.X0, H.SPAN = -0.72, 1.4                                    # place of the pot, way from t = 0 to t = 1
LONG = 0.6                                                   # the stick


def build():
    C.start(False)
    H.corner()
    over = H.vine()
    pts = [Vector((H.X0 + H.SPAN * t, 0, H.A / (1 - t))) for t in [0.962 * i / 60 for i in range(61)]]
    steep = [(b.z - a.z) / (b.x - a.x) for a, b in zip(pts, pts[1:])]
    assert all(b > a for a, b in zip(steep, steep[1:])), "steeper all the way"
    pole = bpy.data.objects["pole"].location.x
    assert pts[-1].x + 0.028 < pole - 0.03, "it does not touch the pole"
    assert pts[-1].z > 2 * LONG, "the stick is too short"
    over += [o.name for o in bpy.data.objects if o.name.startswith("pot")]
    C.tla((-1.32, 0.2, 0), 1.08, facing=10, aim_r=(20, 10, 0), aim_l=(70, -30, 0), tail=-52)
    bpy.context.view_layer.update()
    h = bpy.data.objects["tla-hand1"].matrix_world.translation + Vector((0.0, -0.035, 0))
    S.box("stick", (h.x, h.y, LONG / 2), (0.045, 0.02, LONG), STICK, bevel=0.004)
    over.append("stick")
    for k in range(1, 9):
        S.box(f"notch{k}", (h.x + 0.01, h.y - 0.0105, LONG * k / 9), (0.026, 0.003, 0.009), NOTCH, bevel=0)
        over.append(f"notch{k}")
    C.mac((1.32, 0.05, 0), 0.62, facing=-38, aim_r=(92, 2, 0), aim_l=(20, 16, 0), mood="curious")
    bpy.context.view_layer.update()
    m = bpy.data.objects["mac-hand_r"].matrix_world.translation.copy()
    c = m + Vector((-0.02, -0.02, -0.17))                    # a tiny can hangs from the hand
    S.cyl("can", c, 0.066, 0.1, TIN, verts=48)
    C.torus("can-rim", c + Vector((0, 0, 0.05)), 0.06, 0.006, TIN_D)
    C.tube("can-handle", [c + Vector((0.055, 0, 0.04)), c + Vector((0.05, 0, 0.13)), m + Vector((-0.02, -0.02, 0)), c + Vector((-0.05, 0, 0.13)), c + Vector((-0.055, 0, 0.04))], 0.008, TIN_D)
    S.capsule("can-spout", c + Vector((-0.055, 0, -0.02)), c + Vector((-0.15, 0, 0.06)), 0.011, TIN)
    S.sphere("can-rose", c + Vector((-0.155, 0, 0.065)), (0.022, 0.022, 0.022), TIN_D)
    over += ["can", "can-rim", "can-handle", "can-spout", "can-rose"]
    for o in bpy.data.objects:
        if o.name in over or o.name.startswith("brick"):
            o.display.show_shadows = False
    return over, ["vine", "pole", "stick", "can"], {"vines": 1, "poles": 1, "sticks": 1, "cans": 1, "steeperAllTheWay": True}


if __name__ == "__main__":
    os.makedirs(C.OUT, exist_ok=True)
    over, ask, facts = build()
    hands = [C.holding("tla", 1), C.holding("mac", -1)]      # the stick and the can
    C.SKY = (0.9, 0.95, 0.95)
    bpy.context.scene.display.light_direction = Vector(((-0.45, 0.2, 0.87))).normalized()
    C.shot(NAME, (-0.06, -3.9, 1.2), (-0.06, 0.3, 1.0), 37)
    seen = {k: v["part_seen"] for k, v in exact.layers(C.OUT, NAME, ask, over + hands, bare=over).items()}
    print(seen)
    assert min(seen.values()) > 0.6
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump({**facts, "partSeen": seen, "size_px": [S.W, S.H]}, f, indent=1)
    print("ok:blockout", NAME)
