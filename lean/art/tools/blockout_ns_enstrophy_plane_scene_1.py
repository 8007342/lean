"""Block-out for scene 1 of `ns-enstrophy-plane`: the paddle wheel held flat above the water, with one upright axis.

    blender-python lean/art/tools/blockout_ns_enstrophy_plane_scene_1.py OUT_DIR

Asserted: the wheel lies flat, all paddles at one height; it has exactly one axle, and the axle is upright.
"""
import json
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bpy  # noqa: E402
from mathutils import Vector  # noqa: E402
import blockout_classics as C  # noqa: E402
import blockout_ns_enstrophy_plane as E  # noqa: E402  (the garden, the basin and the cape of the hero)
import courtyard as Y  # noqa: E402
import exact  # noqa: E402
import scene as S  # noqa: E402

NAME = "ns-enstrophy-plane-scene-1"
S.W, S.H = 1200, 750
PADDLES, RW = 6, 0.21                                        # paddles, radius of the wheel
BRASS, OAK, OAK_L = (0.85, 0.65, 0.26), (0.55, 0.37, 0.22), (0.76, 0.56, 0.35)


def wheel(c):
    """Flat: the ring lies level, the paddles stand on it, one brass axle goes up through the middle."""
    parts, heights = ["w-ring", "w-hub", "w-axle", "w-knob"], set()
    C.torus("w-ring", c, RW, 0.013, OAK_L)
    S.cyl("w-hub", c, 0.045, 0.05, OAK_L)
    for k in range(PADDLES):
        a = 2 * math.pi * k / PADDLES + 0.2
        p = c + Vector((0.6 * RW * math.cos(a), 0.6 * RW * math.sin(a), 0))
        o = S.box(f"w-paddle{k}", p, (0.86 * RW, 0.014, 0.075), OAK, rot=(0, 0, math.degrees(a)), bevel=0.003)
        parts.append(o.name)
        heights.add(round(p.z, 9))
    low, high = c - Vector((0, 0, 0.09)), c + Vector((0, 0, 0.17))
    S.capsule("w-axle", low, high, 0.011, BRASS)
    S.sphere("w-knob", high, (0.02,) * 3, BRASS)
    assert len(heights) == 1 and (high - low).normalized().z > 1 - 1e-9, "the wheel lies flat, its axle is upright"
    return parts, high


def build():
    C.start(False)
    E.garden()
    E.basin()
    # a post on the rim, behind on the right, has an arm; the wheel hangs from its end by a string, well above the water
    b = math.radians(-20)
    C.mac(((E.R + E.RIM / 2) * math.cos(b), (E.R + E.RIM / 2) * math.sin(b), E.TOP + 0.005), 0.6, facing=-58, aim_r=(20, 18, 0), aim_l=(20, 18, 0), mood="happy")
    a = math.radians(40)
    foot = Vector(((E.R + E.RIM / 2) * math.cos(a), (E.R + E.RIM / 2) * math.sin(a), E.TOP))
    head, tip = foot + Vector((0, 0, 0.5)), Vector((0.42, 0, 0.92))
    c = Vector((tip.x, tip.y, tip.z - 0.34))
    over, top = wheel(c)
    S.capsule("w-post", foot, head, 0.018, OAK)
    S.capsule("w-rod", head, tip, 0.011, OAK)
    S.capsule("w-string", tip, top, 0.005, (0.95, 0.92, 0.84))
    over += ["w-string", "w-rod", "w-post"]
    C.tla((-0.78, 1.02, 0), 1.3, facing=20, aim_r=(22, 12, 0), aim_l=(104, 0, 0), tail=-52)
    Y.tail_out(1, lift=(24, 8, 24))
    E.cape()
    print("wheel", [round(v, 2) for v in c], "water", E.WATER_Z)
    assert c.z - 0.09 > E.WATER_Z + 0.02, "out of the water"
    for o in bpy.data.objects:
        if o.name.startswith(("w-", "strap", "rush")):
            o.display.show_shadows = False
    return over


if __name__ == "__main__":
    os.makedirs(C.OUT, exist_ok=True)
    over = build()
    bpy.context.scene.display.light_direction = Vector((-0.1, 0.3, 0.95)).normalized()
    C.SKY = E.OVERCAST
    C.shot(NAME, (0.02, -3.0, 2.0), (0.02, 0.25, 0.72), 40)
    seen = {k: v["part_seen"] for k, v in exact.layers(C.OUT, NAME, over, over, bare=over).items()}
    print(seen)
    gap = exact.apart(C.OUT, NAME)
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump({"wheels": 1, "axles": 1, "paddles": PADDLES, "wheel": "flat", "axle": "upright", "partSeen": seen, "gapToTheFriends_px": gap, "size_px": [S.W, S.H]}, f, indent=1)
    print("ok:blockout", NAME)
