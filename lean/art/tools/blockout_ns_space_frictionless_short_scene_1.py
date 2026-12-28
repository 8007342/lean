"""Block-out for scene 1 of `ns-space-frictionless-short`: four wooden rings fill a peg, and a fifth has no place.

    blender-python lean/art/tools/blockout_ns_space_frictionless_short_scene_1.py OUT_DIR

The rings are derivatives: the estimate seems to need one more than there is. Asserted: four rings on the peg, one in the hand; the peg does
not stand out above the fourth ring.
"""
import json
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bpy  # noqa: E402
from mathutils import Vector  # noqa: E402
import blockout_classics as C  # noqa: E402
import blockout_ns_space_frictionless_short as H  # noqa: E402  (the hero: its room and colours)
import exact  # noqa: E402
import scene as S  # noqa: E402

NAME = "ns-space-frictionless-short-scene-1"
X, Y, RING, THICK = -0.2, -0.12, 0.145, 0.048        # the peg: place; ring: middle radius, half thickness
COLOURS = [(0.82, 0.6, 0.36), (0.72, 0.49, 0.28), (0.86, 0.66, 0.42), (0.76, 0.54, 0.32), (0.9, 0.7, 0.44)]
BASE, BASE_D = (0.36, 0.52, 0.5), (0.28, 0.42, 0.41)


def ring(name, at, color, rot=(0, 0, 0)):
    """A thick flat wooden ring with round edges."""
    o = C.torus(name, at, RING, THICK, color, rot=rot)
    return o


def build():
    C.start(False)
    H.room()
    z = H.TOP
    S.cyl("base", (X, Y, z + 0.022), 0.235, 0.044, BASE)
    S.cyl("base-top", (X, Y, z + 0.05), 0.21, 0.014, BASE_D)
    z += 0.057
    over = ["base", "base-top", "peg"]
    for k in range(4):
        ring(f"ring{k}", (X, Y, z + THICK * (2 * k + 1)), COLOURS[k])
        over.append(f"ring{k}")
    top = z + 8 * THICK
    S.cyl("peg", (X, Y, (z + top - 0.012) / 2), RING - THICK - 0.014, top - 0.012 - z, BASE)
    C.tla((X, 0.5, 0), 1.42, facing=0, aim_r=(58, -14, 0), aim_l=(58, -14, 0), tail=58)
    body = bpy.data.objects["tla-body"]
    for k in range(2):
        o = C.torus(f"tla-scarf{k}", (0, -0.03, 0.735 - 0.055 * k), 0.155 + 0.012 * k, 0.042, H.SCARF if k else H.CREAM, rot=(8, 0, 0))
        o.parent = body
    a, b = H.world("tla-hand-1"), H.world("tla-hand1")
    print("hands", [round(v, 2) for v in a], [round(v, 2) for v in b])
    C.mac((0.86, -0.12, H.TOP), 0.56, facing=-10, aim_r=(104, -62, 0), aim_l=(20, 16, 0), mood="curious")
    m = H.world("mac-hand_r")
    at = m + Vector((-RING, -0.03, 0.02))
    ring("ring4", at, COLOURS[4], rot=(80, 0, -8))
    over.append("ring4")
    assert sum(o.name.startswith("ring") for o in bpy.data.objects) == 5
    assert top - 0.012 < z + 8 * THICK, "the peg does not stand out above the fourth ring"
    assert (at - Vector((X, Y, top))).length > 0.4, "the fifth ring is not on the peg"
    for o in bpy.data.objects:
        if o.name.startswith(("ring", "base", "peg", "frost", "bar", "window", "plank", "lamp")):
            o.display.show_shadows = False
    return over


if __name__ == "__main__":
    S.W, S.H = 1200, 750
    os.makedirs(C.OUT, exist_ok=True)
    over = build()
    hand = C.holding("mac", -1)                              # in the layer, and in the bare layout too
    C.SKY = H.DUSK
    bpy.context.scene.display.light_direction = Vector((0.2, 0.2, 0.95)).normalized()
    C.shot(NAME, (0.1, -2.95, 1.55), (0.1, 0.1, 0.84), 39)
    seen = {k: v["part_seen"] for k, v in exact.layers(C.OUT, NAME, [f"ring{k}" for k in range(5)], over + [hand], bare=over).items()}
    print(seen)
    assert min(seen.values()) > 0.5
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump({"ringsOnThePeg": 4, "ringsInTheHand": 1, "freeRoomOnThePeg": 0, "partSeen": seen, "size_px": [S.W, S.H]}, f, indent=1)
    print("ok:blockout", NAME)
