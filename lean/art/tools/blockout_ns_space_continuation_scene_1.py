"""Block-out for scene 1 of `ns-space-continuation`: a paper boat starts a few steps before the gate; Tlatoāni waits behind it.

    blender-python lean/art/tools/blockout_ns_space_continuation_scene_1.py OUT_DIR

The channel, the gate and the garden are those of the hero. Asserted: along the channel the order is boat, gate, Tlatoāni; the gate is open;
the water is below the band on both sides of the gate.
"""
import json
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bpy  # noqa: E402
from mathutils import Vector  # noqa: E402
import blockout_classics as C  # noqa: E402
import blockout_ns_space_certificate as B  # noqa: E402  (its paper boat)
import blockout_ns_space_continuation as H  # noqa: E402  (the hero)
import courtyard as Y  # noqa: E402
import exact  # noqa: E402
import scene as S  # noqa: E402

NAME = "ns-space-continuation-scene-1"
BOAT, WAIT_Y = Vector((0.02, 0.35, H.WATER + 0.006)), 2.35


def build():
    C.start(False)
    H.channel()
    H.gate()
    H.garden()
    B.BOAT, B.BOAT_L, B.BOAT_TURN = BOAT, 0.34, 52
    boat, _ = B.paper_boat()
    # Mācron on the right coping has let the boat go and holds its wooden rod upright
    C.mac((H.HALF + 0.56, 0.35, 0.02), 0.56, facing=-40, aim_r=(30, 16, 0), aim_l=(20, 16, 0), mood="happy")
    h = H.world("mac-hand_r")
    S.capsule("hook-rod", h + Vector((0, 0, -0.16)), h + Vector((-0.02, 0, 0.36)), 0.01, H.OAK)
    # Tlatoāni on the left bank behind the gate, bent a little to the water, both hands ready
    C.tla((-(H.HALF + 0.98), WAIT_Y, 0.02), 1.25, facing=34, aim_r=(52, 4, 0), aim_l=(52, 10, 0), tail=-50)
    Y.tail_out(-1, 1.3)
    H.boots()
    assert BOAT.y + 0.17 < H.GATE_Y < WAIT_Y - 0.4, "first the boat, then the gate, then Tlatoāni"
    assert H.GATE_LOW > H.BAND + H.BAND_H / 2 + 0.1 and H.GATE_LOW - H.WATER > 0.34, "the gate is open wide enough for the boat"
    assert H.WATER < H.BAND - H.BAND_H / 2
    for o in bpy.data.objects:
        if o.name.startswith(("tuft", "tree", "boat", "hook")):
            o.display.show_shadows = False
    print("hand", [round(v, 2) for v in h])
    return boat + ["band-1", "band1"]


if __name__ == "__main__":
    S.W, S.H = 1200, 750
    os.makedirs(C.OUT, exist_ok=True)
    over = build()
    C.SKY = H.SKY
    bpy.context.scene.display.light_direction = Vector((0.35, 0.25, 0.9)).normalized()
    C.shot(NAME, (0.35, -2.35, 1.55), (-0.12, 1.1, 0.2), 32)
    seen = {k: v["part_seen"] for k, v in exact.layers(C.OUT, NAME, ["boat-peak", "band-1", "band1"], over, bare=over).items()}
    print(seen)
    assert seen["boat-peak"] > 0.7
    gap = exact.apart(C.OUT, NAME)
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump({"boats": 1, "gates": 1, "alongTheChannelM": {"boat": BOAT.y, "gate": H.GATE_Y, "tlatoani": WAIT_Y}, "partSeen": seen, "gapToTheFriends_px": gap, "size_px": [S.W, S.H]}, f, indent=1)
    print("ok:blockout", NAME)
