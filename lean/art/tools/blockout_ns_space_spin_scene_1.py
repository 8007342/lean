"""Block-out for scene 1 of `ns-space-spin`: three rings of string round the hub of one pinwheel.

    blender-python lean/art/tools/blockout_ns_space_spin_scene_1.py OUT_DIR

The rings are the scales r of the proof, from very small to wide. Asserted: one common centre; each ring is at least twice as wide as the one
inside it; Mācron's hand is on the widest one.
"""
import json
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bpy  # noqa: E402
from mathutils import Vector  # noqa: E402
import blockout_classics as C  # noqa: E402
import blockout_ns_space_spin as H  # noqa: E402  (the hero: its terrace and pinwheels)
import exact  # noqa: E402
import scene as S  # noqa: E402

NAME = "ns-space-spin-scene-1"
HUB = Vector((0.12, H.RAIL_Y - 0.05, 1.27))
RINGS, WHEEL = (0.075, 0.185, 0.45), 0.155
STRING, KNOT = (0.16, 0.27, 0.46), (0.1, 0.17, 0.32)


def move(prefix, joint, to):
    """Moves a whole figure sideways, so that its hand is at the point `to` (same height)."""
    d = to - H.world(joint)
    assert abs(d.z) < 1e-3
    for o in bpy.data.objects:
        if o.name.startswith(prefix) and o.parent is None:
            o.location += Vector((d.x, d.y, 0))


def on_ring(z, side):
    """The point of the widest ring at this height."""
    r = RINGS[2]
    return Vector((HUB.x + side * math.sqrt(r * r - (z - HUB.z) ** 2), HUB.y - 0.03, z))


def build():
    C.start(False)
    H.terrace()
    S.capsule("pole", (HUB.x, H.RAIL_Y, H.RAIL_Z), (HUB.x, H.RAIL_Y, HUB.z), 0.016, H.OAK)
    S.sphere("foot", (HUB.x, H.RAIL_Y, H.RAIL_Z), (0.05, 0.05, 0.03), H.OAK)
    H.wheel("one", HUB.x, HUB.y, HUB.z, WHEEL, 0)
    S.sphere("hub", (HUB.x, HUB.y - 0.01, HUB.z), (0.02, 0.016, 0.02), H.AMBER_D)
    over = ["wheel-one", "hub", "pole"]
    for k, r in enumerate(RINGS):                            # each ring is tied to the pole below the hub
        C.torus(f"ring{k}", (HUB.x, HUB.y - 0.03, HUB.z), r, 0.0085, STRING, rot=(90, 0, 0))
        S.sphere(f"knot{k}", (HUB.x, HUB.y - 0.03, HUB.z - r), (0.016, 0.014, 0.016), KNOT)
        over += [f"ring{k}", f"knot{k}"]
    C.tla((-0.93, 0.32, 0), 1.25, facing=22, aim_r=(22, 12, 0), aim_l=(74, 4, 0), tail=40, head_tilt=-4)
    body = bpy.data.objects["tla-body"]
    for k in range(2):
        o = C.torus(f"tla-scarf{k}", (0, -0.03, 0.735 - 0.055 * k), 0.155 + 0.012 * k, 0.042, H.SCARF if k else H.SCARF_L, rot=(8, 0, 0))
        o.parent = body
    h = H.world("tla-hand1")
    ball = h + Vector((0.02, -0.02, 0.075))                   # the rest of the string, on Tlatoāni's hand
    S.sphere("ball", ball, (0.062, 0.062, 0.058), STRING)
    for k in range(5):
        C.torus(f"ball-turn{k}", ball, 0.0605, 0.004, KNOT, rot=(35 + 28 * k, 20 * k - 40, 0))
    over += ["ball"] + [f"ball-turn{k}" for k in range(5)]
    C.mac((0.9, H.RAIL_Y - 0.02, 0.785), 0.5, facing=-14, aim_r=(128, -62, 0), aim_l=(24, 18, 0), mood="curious")
    m = H.world("mac-hand_r")
    move("mac", "mac-hand_r", on_ring(m.z, 1) + Vector((0.012, -0.02, 0)))
    for o in bpy.data.objects:
        if o.name.startswith(("cloud", "hill", "far-", "pole", "ball", "ring", "knot", "hub", "leaf")):
            o.display.show_shadows = False
    print("hands", [round(v, 2) for v in H.world("tla-hand1")], [round(v, 2) for v in H.world("mac-hand_r")], "mac", [round(v, 2) for v in H.world("mac-body")])
    assert all(b > 2 * a for a, b in zip(RINGS, RINGS[1:])), "each ring is clearly larger than the one inside it"
    assert len({tuple(round(v, 6) for v in H.world(f"ring{k}")) for k in range(3)}) == 1, "one centre"
    assert (H.world("mac-hand_r") - on_ring(m.z, 1)).length < 0.03, "Mācron holds the widest ring"
    return over


if __name__ == "__main__":
    S.W, S.H = 1200, 750
    os.makedirs(C.OUT, exist_ok=True)
    over = build()
    hands = [C.holding("tla", 1), C.holding("mac", -1)]      # a hand that holds a thing of the layer is in the layer, and in the bare layout
    C.SKY = H.SKY
    bpy.context.scene.display.light_direction = Vector((-0.3, 0.25, 0.92)).normalized()
    C.shot(NAME, (-0.07, -3.3, 1.5), (-0.07, 0.4, 0.94), 38.5)
    seen = {k: v["part_seen"] for k, v in exact.layers(C.OUT, NAME, ["ring0", "ring1", "ring2"], over + hands, bare=over).items()}
    print(seen)
    assert min(seen.values()) > 0.9
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump({"pinwheels": 1, "rings": 3, "ringRadiiM": RINGS, "centres": 1, "partSeen": seen, "size_px": [S.W, S.H]}, f, indent=1)
    print("ok:blockout", NAME)
