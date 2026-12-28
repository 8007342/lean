"""Block-out for scene 1 of `ns-space-friction-to-zero`: one sandglass in front of all three jars.

    blender-python lean/art/tools/blockout_ns_space_friction_to_zero_scene_1.py OUT_DIR

The bound on the derivatives does not need the friction. So one time T serves for every viscosity: one sandglass, three jars (counted). The
ribbons are those of the hero, and sand is left in the upper bulb.
"""
import json
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bpy  # noqa: E402
from mathutils import Vector  # noqa: E402
import blockout_classics as C  # noqa: E402
import blockout_ns_space_friction_to_zero as H  # noqa: E402  (the hero: its jars, sandglass and room)
import courtyard as Y  # noqa: E402
import exact  # noqa: E402
import scene as S  # noqa: E402

NAME = "ns-space-friction-to-zero-scene-1"
UP = 0.3                                                     # the rack stands on a chest, so that the sandglass hides no ribbon


def build():
    C.start(False)
    H.P.EVENING = H.FROST
    H.P.room()
    for o in list(bpy.data.objects):
        if o.name.startswith(("floorpot", "basket", "tree")):
            bpy.data.objects.remove(o, do_unlink=True)
    low = H.TOP
    S.bench(low, (3.1, 1.1), y=0.0)
    H.TOP, H.FOOT = low + UP, low + UP + 0.05
    H.JARS = [(n, x + 0.12, nu) for n, x, nu in H.JARS]
    over, far = H.jars()
    mid = (H.JARS[0][1] + H.JARS[-1][1]) / 2
    S.box("chest", (mid, 0.02, low + UP / 2), (1.42, 0.5, UP), H.OAK_D, bevel=0.012)
    over.append("chest")
    before = {o.name for o in bpy.data.objects}
    H.G.TOP = low
    _, up = H.G.sandglass(mid - 0.02, -0.4)
    glass = [o.name for o in bpy.data.objects if o.name not in before]
    over += glass
    assert 0.2 < up < 0.95, "sand is left in the upper bulb"
    assert sum(n == "sand-up" for n in glass) == 1 and len(H.JARS) == 3, "one sandglass, three jars"
    S.box("step", (-1.4, 1.0, 0.22), (1.3, 0.46, 0.44), H.OAK_D, bevel=0.012)
    C.tla((-1.36, 0.98, 0.44), 1.04, facing=14, aim_r=(20, 10, 0), aim_l=(20, 10, 0), tail=-56)
    Y.tail_out(-1, 1.4)
    body = bpy.data.objects["tla-body"]
    for k in range(2):
        o = C.torus(f"tla-scarf{k}", (0, -0.03, 0.735 - 0.055 * k), 0.155 + 0.012 * k, 0.042, H.SCARF if k else H.CREAM, rot=(8, 0, 0))
        o.parent = body
    C.mac((mid + 1.1, -0.12, low), 0.5, facing=-24, aim_r=(20, 16, 0), aim_l=(20, 20, 0), mood="happy")
    for o in bpy.data.objects:
        if o.name in over or o.name.startswith(("shelf", "pot", "leaf")):
            o.display.show_shadows = False
    return over, [f"ribbon-{n}" for n, _, _ in H.JARS] + ["sand-up", "sand-down"], {"jars": 3, "sandglasses": 1, "farthestFromFrictionlessM": far, "sandHeightInUpperBulb": up}


if __name__ == "__main__":
    S.W, S.H = 1200, 750
    os.makedirs(C.OUT, exist_ok=True)
    over, ask, facts = build()
    C.SKY = H.FROST
    bpy.context.scene.display.light_direction = Vector(((0.25, 0.2, 0.95))).normalized()
    C.shot(NAME, (-0.06, -3.4, 1.6), (-0.06, 0.1, 0.98), 36.5)
    seen = {k: v["part_seen"] for k, v in exact.layers(C.OUT, NAME, ask, over, bare=over).items()}
    print(seen)
    assert min(seen.values()) > 0.8
    gap = exact.apart(C.OUT, NAME)
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump({**facts, "partSeen": seen, "gapToTheFriends_px": gap, "size_px": [S.W, S.H]}, f, indent=1)
    print("ok:blockout", NAME)
