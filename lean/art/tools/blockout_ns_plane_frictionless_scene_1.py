"""Block-out for scene 1 of `ns-plane-frictionless`: the stone carries a small red flag; the same flag stands at three earlier places.

    blender-python lean/art/tools/blockout_ns_plane_frictionless_scene_1.py OUT_DIR

The flag is the spin of one small piece of fluid. Asserted: four flags with one shape, one size and one colour; the three on the ice stand
on the trace behind the stone, in order.
"""
import json
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bpy  # noqa: E402
from mathutils import Vector  # noqa: E402
import blockout_classics as C  # noqa: E402
import blockout_ns_plane_frictionless as H  # noqa: E402  (the hero: its pond, trace and stone)
import courtyard as Y  # noqa: E402
import exact  # noqa: E402
import scene as S  # noqa: E402

NAME = "ns-plane-frictionless-scene-1"
AT, FLAG, POLE = (2.55, 4.1, 5.05), (0.88, 0.16, 0.2), (0.4, 0.28, 0.2)      # the three places on the path


def flag_mesh():
    """A pole and a small swallow-tailed ribbon."""
    pole = [(0.007 * math.cos(math.pi * k / 4), 0.007 * math.sin(math.pi * k / 4), z) for z in (0, 0.3) for k in range(8)]
    n = 14
    cloth = [(0.006 + 0.17 * i / n, -0.014 * math.sin(2 * math.pi * i / n) * i / n, z) for i in range(n + 1) for z in (0.195, 0.295)]
    cloth[-1], cloth[-2] = (0.2, 0.0, 0.295), (0.2, 0.0, 0.195)
    mid = (0.15, 0.0, 0.245)
    vs = pole + cloth + [mid]
    fs = [(k, (k + 1) % 8, 8 + (k + 1) % 8, 8 + k) for k in range(8)] + [tuple(range(8, 16))]
    first = len(fs)
    b = 16
    fs += [(b + 2 * i, b + 2 * i + 2, b + 2 * i + 3, b + 2 * i + 1) for i in range(n - 1)]
    e = b + 2 * (n - 1)
    fs += [(e, e + 2, len(vs) - 1), (e + 1, len(vs) - 1, e + 3), (e, len(vs) - 1, e + 1)]
    me = bpy.data.meshes.new("flag")
    me.from_pydata(vs, [], fs)
    me.materials.append(S.mat(POLE))
    me.materials.append(S.mat(FLAG))
    me.polygons.foreach_set("material_index", [0] * first + [1] * (len(fs) - first))
    return me


def build():
    C.start(False)
    H.garden()
    H.trace()
    p, u = H.path(H.STONE_AT), H.heading(H.STONE_AT)
    H.curling_stone("stone", p, math.degrees(math.atan2(u.y, u.x)))
    me = flag_mesh()
    flags = []
    for k, q in enumerate([H.path(t) for t in AT] + [p + Vector((-0.04, 0.06, 0.15))]):
        o = bpy.data.objects.new(f"flag{k}", me)
        bpy.context.scene.collection.objects.link(o)
        o.location = q
        flags.append(o)
    assert len(flags) == 4 and len({o.data.name for o in flags}) == 1 and all(tuple(o.scale) == (1, 1, 1) for o in flags), "the same flag four times"
    assert AT[0] < AT[1] < AT[2] < H.STONE_AT, "three earlier places, in order"
    C.tla((-1.25, 1.2, 0.03), 1.12, facing=40, aim_r=(20, 14, 0), aim_l=(52, 8, 0), tail=42, head_tilt=-2)
    Y.tail_out(-1, 1.3)
    H.scarf()
    C.mac((1.62, 2.2, 0.05), 0.52, facing=-24, aim_r=(20, 16, 0), aim_l=(20, 16, 0), mood="happy")
    for o in bpy.data.objects:
        if o.name.startswith("flag"):
            o.display.show_shadows = False
    return [o.name for o in bpy.data.objects if o.name.startswith(("flag", "stone", "trace"))]


if __name__ == "__main__":
    S.W, S.H = 1200, 750
    os.makedirs(C.OUT, exist_ok=True)
    over = build()
    C.SKY = H.SKY
    bpy.context.scene.display.light_direction = Vector((-0.35, 0.3, 0.88)).normalized()
    C.shot(NAME, (0.02, -3.2, 2.35), (0.0, 0.6, 0.3), 37)
    seen = {k: v["part_seen"] for k, v in exact.layers(C.OUT, NAME, [f"flag{k}" for k in range(4)] + ["trace"], over, bare=over).items()}
    print(seen)
    assert min(v for k, v in seen.items() if k != "trace") > 0.9
    gap = exact.apart(C.OUT, NAME)
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump({"flagsOnTheIce": 3, "flagsOnTheStone": 1, "traces": 1, "stones": 1, "partSeen": seen, "gapToTheFriends_px": gap, "size_px": [S.W, S.H]}, f, indent=1)
    print("ok:blockout", NAME)
