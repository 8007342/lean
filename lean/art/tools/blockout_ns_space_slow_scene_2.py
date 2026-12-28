"""Block-out for scene 2 of `ns-space-slow`: a thimble of honey beside the big honey jar.

    blender-python lean/art/tools/blockout_ns_space_slow_scene_2.py OUT_DIR

Asserted: the honey in the thimble is less than a hundredth of the honey in the jar; both hold honey.
"""
import json
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bpy  # noqa: E402
from mathutils import Vector  # noqa: E402
import blockout_classics as C  # noqa: E402
import blockout_ns_space_slow as H  # noqa: E402  (the hero: its kitchen, jar and lathe)
import courtyard as Y  # noqa: E402
import exact  # noqa: E402
import scene as S  # noqa: E402

NAME = "ns-space-slow-scene-2"
JAR, TR, TH = (0.72, -0.02), 0.034, 0.062                    # place of the jar; radius and height of the thimble


def thimble(p):
    """Open at the top, full of honey; p is the middle of its foot."""
    H.lathe("thimble-cup", [(0.72 * TR, 0.0), (0.8 * TR, 0.004), (TR, TH), (0.93 * TR, TH), (0.9 * TR, TH - 0.006)], H.STEEL, p)
    H.lathe("thimble-honey", [(0.5 * TR, TH - 0.012), (0.93 * TR, TH - 0.004), (0.7 * TR, TH + 0.007), (0.3 * TR, TH + 0.011)], H.HONEY, p)
    C.torus("thimble-rim", p + Vector((0, 0, TH)), 0.98 * TR, 0.003, H.STEEL)
    for k in range(2):
        C.torus(f"thimble-line{k}", p + Vector((0, 0, 0.018 + 0.014 * k)), TR * (0.84 + 0.05 * k), 0.0018, (0.55, 0.57, 0.62))
    return ["thimble-cup", "thimble-honey", "thimble-rim", "thimble-line0", "thimble-line1"], math.pi * (0.85 * TR) ** 2 * TH


def build():
    C.start(False)
    H.kitchen()
    H.JR, H.JH, H.LEVEL, H.MOUND = 0.25, 0.47, 0.36, 0.0
    H.jar(*JAR)
    C.mac((0.02, -0.12, H.TOP), 0.54, facing=14, aim_r=(20, 16, 0), aim_l=(20, 16, 0), mood="happy")
    over, small = thimble(Vector((0.37, -0.25, H.TOP)))      # it stands on the counter between Mācron and the jar; no hand holds it
    big = math.pi * (H.JR - 0.012) ** 2 * H.LEVEL
    C.tla((-0.8, 0.6, 0.2), 1.25, facing=26, aim_r=(20, 12, 0), aim_l=(84, -34, 0), tail=30, head_tilt=4)
    Y.tail_out(-1, lift=(24, 8, 24))
    body = bpy.data.objects["tla-body"]
    bpy.ops.mesh.primitive_cone_add(vertices=48, radius1=0.285, radius2=0.12, depth=0.24)
    o = S._finish(bpy.context.active_object, "tla-shawl", H.SHAWL)
    o.parent, o.location, o.scale = body, (0, -0.01, 0.62), (1, 0.86, 1)
    H.lamp(1.3, 0.16)
    for o in bpy.data.objects:
        if o.name.startswith(("thimble", "honey", "jar", "lamp", "shelf", "crock", "bowl", "hook")):
            o.display.show_shadows = False
    print("hands", [round(v, 2) for v in H.world("tla-hand1")], "jar over thimble", round(big / small))
    assert big > 100 * small, "the thimble is far smaller than the jar"
    return over, big / small


if __name__ == "__main__":
    S.W, S.H = 1200, 750
    os.makedirs(C.OUT, exist_ok=True)
    over, times = build()
    C.SKY = H.WALL_D
    bpy.context.scene.display.light_direction = Vector((0.4, 0.2, 0.89)).normalized()
    C.shot(NAME, (0.05, -2.7, 1.62), (0.05, 0.1, 0.95), 35)
    seen = {k: v["part_seen"] for k, v in exact.layers(C.OUT, NAME, ["thimble-cup", "thimble-honey", "honey"], over, bare=over).items()}
    print(seen)
    gap = exact.apart(C.OUT, NAME)
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump({"jars": 1, "thimbles": 1, "honeyInJarOverHoneyInThimble": round(times), "partSeen": seen, "gapToTheFriends_px": gap, "size_px": [S.W, S.H]}, f, indent=1)
    print("ok:blockout", NAME)
