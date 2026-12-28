"""Block-out for the hero of `ns-sobolev-six`: a very thin, very high spike of sand, and a small cup that has room for all of it.

    blender-python lean/art/tools/blockout_ns_sobolev_six.py OUT_DIR

The theorem bounds the integral of |u|^6. It gives no bound for the height of a peak: a thin peak may be as high as it likes. Asserted: one
spike, far higher than wide and higher than Tlatoāni; the volume of the whole spike is smaller than the room in the cup.
"""
import json
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bpy  # noqa: E402
from mathutils import Vector  # noqa: E402
import blockout_classics as C  # noqa: E402
import blockout_ns_sobolev_six_scene_1 as H  # noqa: E402  (scene 1: its shed and colours)
import exact  # noqa: E402
import scene as S  # noqa: E402

NAME = "ns-sobolev-six"
S.W, S.H = 1600, 1000
TOP, A, WIDE, R, HIGH = H.TOP, 1.22, 0.029, 0.112, 0.235     # table; the spike: height, width; the cup: radius, height
AT, CUP = Vector((0.12, -0.05, H.TOP)), Vector((0.5, -0.2, H.TOP))
TEAL, TEAL_D, TIN, TIN_D, CORD, DUST, DUST_D = (0.05, 0.48, 0.5), (0.03, 0.3, 0.32), (0.62, 0.66, 0.68), (0.45, 0.49, 0.52), (0.85, 0.74, 0.55), (0.72, 0.5, 0.36), (0.6, 0.4, 0.28)


def spike():
    C.heap("spike", AT.x, AT.y, A, WIDE, H.SAND_L, TOP)
    vol = 2 * math.pi * A * WIDE ** 2                        # of the whole bell, also of the part outside the drawing
    inside = math.pi * (R - 0.01) ** 2 * (HIGH - 0.015)
    assert vol < 0.95 * inside, "all the sand of the spike has room in the cup"
    assert A > 15 * 2.355 * WIDE and TOP + A > 1.3 * 1.2, "far higher than wide, and far above Tlatoāni"
    return ["spike"], vol / inside


def cup():
    S.cyl("cup-foot", CUP + Vector((0, 0, 0.0075)), R, 0.015, TEAL, verts=64)
    H.L.lathe("cup-side", [(R - 0.001, 0.0), (R, 0.0), (R, HIGH), (R - 0.01, HIGH), (R - 0.01, 0.015), (0.004, 0.015)], TEAL, CUP)
    S.cyl("cup-in", CUP + Vector((0, 0, 0.02)), R - 0.011, 0.006, TEAL_D, verts=64)
    C.torus("cup-rim", CUP + Vector((0, 0, HIGH)), R - 0.005, 0.009, TEAL)
    return ["cup-foot", "cup-side", "cup-in", "cup-rim"]


def funnel():
    """A tin funnel on three thin legs above the point of the spike."""
    z = TOP + A + 0.05
    H.L.lathe("funnel", [(0.012, 0.0), (0.016, 0.07), (0.15, 0.24), (0.158, 0.24), (0.024, 0.065), (0.02, 0.0)], TIN, Vector((AT.x, AT.y, z)))
    C.torus("funnel-rim", Vector((AT.x, AT.y, z + 0.24)), 0.154, 0.008, TIN_D)
    C.torus("funnel-ring", Vector((AT.x, AT.y, z + 0.13)), 0.1, 0.009, TIN_D)
    for k, deg in enumerate((90, 205, 335)):
        a = math.radians(deg)
        u = Vector((math.cos(a), math.sin(a), 0))
        S.capsule(f"funnel-leg{k}", Vector((AT.x, AT.y, z + 0.13)) + u * 0.1, Vector((AT.x, AT.y, TOP + 0.005)) + u * 0.27, 0.009, TIN_D)
    S.capsule("funnel-tap", (AT.x - 0.02, AT.y, z + 0.03), (AT.x - 0.1, AT.y, z + 0.03), 0.007, TIN_D)
    return [o.name for o in bpy.data.objects if o.name.startswith("funnel")], Vector((AT.x - 0.1, AT.y, z + 0.03))


def build():
    C.start(False)
    H.shed()
    for o in bpy.data.objects:                               # the lamp hangs beside the funnel; the shelf is at the left
        if o.name.startswith("lamp"):
            o.location += Vector((0.95, 0.25, 0.12))
        if o.name.startswith("shelf"):
            o.location += Vector((-2.05, 0, 0.18))
    over, part = spike()
    over += cup()
    more, tap = funnel()
    over += more
    C.tla((-0.72, 0.42, 0), 1.2, facing=16, aim_r=(20, 10, 0), aim_l=(108, -10, 0), tail=-46, head_tilt=-6)
    body = bpy.data.objects["tla-body"]
    for k in range(2):
        o = C.torus(f"tla-scarf{k}", (0, -0.03, 0.735 - 0.055 * k), 0.155 + 0.012 * k, 0.042, DUST if k else DUST_D, rot=(8, 0, 0))
        o.parent = body
    bpy.context.view_layer.update()
    h = bpy.data.objects["tla-hand1"].matrix_world.translation + Vector((0, -0.03, 0))
    C.tube("cord", [tap, (tap + h) / 2 + Vector((0, 0, -0.05)), h, h + Vector((0.005, -0.01, -0.13))], 0.0065, CORD)
    over.append("cord")
    C.mac((0.86, -0.12, TOP), 0.52, facing=-32, aim_r=(62, 0, 0), aim_l=(20, 16, 0), mood="happy")
    for o in bpy.data.objects:
        if o.name in over or o.name.startswith(("shelf", "plank", "lamp")):
            o.display.show_shadows = False
    return over, ["spike", "cup-side"], {"spikes": 1, "cups": 1, "heightOverWidth": round(A / (2.355 * WIDE), 1), "sandOverRoomInTheCup": round(part, 3)}


if __name__ == "__main__":
    os.makedirs(C.OUT, exist_ok=True)
    over, ask, facts = build()
    hands = [C.holding("tla", 1)]                            # it holds the cord
    C.SKY = H.WALL_D
    bpy.context.scene.display.light_direction = Vector(((0.15, 0.25, 0.95))).normalized()
    C.shot(NAME, (0.0, -3.45, 1.75), (0.0, 0.1, 1.05), 34)
    seen = {k: v["part_seen"] for k, v in exact.layers(C.OUT, NAME, ask, over + hands, bare=over).items()}
    print(seen)
    assert min(seen.values()) > 0.5
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump({**facts, "partSeen": seen, "size_px": [S.W, S.H]}, f, indent=1)
    print("ok:blockout", NAME)
