"""Block-out for scene 1 of `ns-start-decides`: three pairs of glass maps on a shelf. The curves of a pair part more and more.

    blender-python lean/art/tools/blockout_ns_start_decides_scene_1.py OUT_DIR

Asserted: on the first pair the curves are nowhere equal and nearly cover each other; from pair to pair the smallest distance is larger than
the largest one before.
"""
import json
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bpy  # noqa: E402
from mathutils import Vector  # noqa: E402
import blockout_classics as C  # noqa: E402
import blockout_ns_start_decides as H  # noqa: E402  (the hero: its hut and colours)
import courtyard as Y  # noqa: E402
import exact  # noqa: E402
import scene as S  # noqa: E402

NAME = "ns-start-decides-scene-1"
TOP, W, HT, CURVES = 0.5, 0.6, 0.46, 3                      # shelf; size of a map; curves on each
PLACES, GROW = (-0.86, -0.16, 0.54), (0.016, 0.055, 0.16)    # middles of the pairs; size of the change, part of the map's height


def curve(j, k, u):
    """Curve k on the first map of pair j: the same three curves, a little farther on in time."""
    a = 2 * math.pi
    return -0.34 + 0.27 * k + 0.055 * math.sin(a * (0.9 * u + 0.12 * k + 0.13 * j)) + 0.025 * math.sin(a * (1.8 * u - 0.15 * k + 0.2 * j))


def change(j, k, u):
    return GROW[j] * (0.85 + 0.15 * math.sin(2 * math.pi * (u + 0.2 * k)))


def build():
    C.start(False)
    H.hut()
    S.box("shelf", (0.08, 0.02, TOP - 0.03), (2.9, 0.44, 0.06), H.OAK, bevel=0.012)
    S.box("shelf-low", (0.08, 0.04, 0.2), (2.7, 0.38, 0.045), H.OAK_D, bevel=0.01)
    S.box("shelf-back", (0.08, 0.2, TOP + 0.03), (2.9, 0.04, 0.07), H.OAK_D, bevel=0.008)
    for x in (-1.32, 1.48):
        S.box(f"shelf-side{x}", (x, 0.02, (TOP - 0.06) / 2), (0.06, 0.4, TOP - 0.06), H.OAK_D, bevel=0.008)
    lean = math.radians(14)
    up, out = Vector((0, math.sin(lean), math.cos(lean))), Vector((0, -math.cos(lean), math.sin(lean)))
    over, spans = [], []
    for j, x in enumerate(PLACES):
        mid = Vector((x, 0.06, TOP + 0.012)) + up * (HT / 2)
        for n, (dx, dz, dy, c) in enumerate(((0.02, 0.018, 0.0, H.GLASS), (0.0, 0.0, 0.014, H.GLASS_L))):
            S.box(f"map{j}{n}", mid + RIGHT * dx + up * dz + out * dy, (W, 0.008, HT), c, rot=(-14, 0, 0), bevel=0)
            over.append(f"map{j}{n}")
        d = [change(j, k, i / 60) for k in range(CURVES) for i in range(61)]
        spans.append((round(min(d) * HT, 4), round(max(d) * HT, 4)))
        for k in range(CURVES):
            for n, c in ((0, H.BRASS), (1, H.VIOLET)):
                C.tube(f"line{j}{n}{k}", [mid + RIGHT * (W * (0.94 * i / 60 - 0.47)) + up * (HT * (curve(j, k, i / 60) + (0 if n else change(j, k, i / 60)))) + out * (0.022 + 0.002 * n) for i in range(61)], 0.0038, c)
                over.append(f"line{j}{n}{k}")
    assert spans[0][0] > 0 and all(b[0] > a[1] for a, b in zip(spans, spans[1:])), "farther and farther apart, from pair to pair"
    gap = min(curve(j, k + 1, i / 60) - curve(j, k, i / 60) for j in range(3) for k in range(CURVES - 1) for i in range(61))
    assert GROW[2] < 0.9 * gap, "it is clear which two curves belong together"
    S.box("step", (-0.5, 1.2, 0.5), (1.4, 0.46, 1.0), H.OAK, bevel=0.012)
    C.tla((-0.5, 1.18, 1.0), 0.78, facing=8, aim_r=(20, 10, 0), aim_l=(20, 10, 0), tail=-50, head_tilt=4)
    Y.tail_out(-1, 1.4)
    body = bpy.data.objects["tla-body"]
    bpy.ops.mesh.primitive_cone_add(vertices=48, radius1=0.3, radius2=0.14, depth=0.46)
    o = S._finish(bpy.context.active_object, "tla-cape", H.CAPE)
    o.parent, o.location, o.scale = body, (0, 0.0, 0.51), (1, 0.88, 1)
    o = C.torus("tla-hood", (0, 0.03, 0.74), 0.17, 0.055, H.CAPE_D, rot=(-8, 0, 0))
    o.parent = body
    C.mac((1.18, -0.02, TOP), 0.5, facing=-40, aim_r=(46, 4, 0), aim_l=(20, 16, 0), mood="curious")
    for o in bpy.data.objects:
        if o.name.startswith(("map", "line", "leaf", "hill", "front", "frame", "lamp", "slope", "door", "wall")):
            o.display.show_shadows = False
    print("distances", spans)
    return over, spans


RIGHT = Vector((1, 0, 0))
if __name__ == "__main__":
    S.W, S.H = 1200, 750
    os.makedirs(C.OUT, exist_ok=True)
    over, spans = build()
    C.SKY = H.SKY
    bpy.context.scene.display.light_direction = Vector((0.2, 0.15, 0.97)).normalized()
    C.shot(NAME, (0.08, -2.95, 1.45), (0.08, 0.2, 0.9), 37)
    things = [f"line{j}{n}{k}" for j in range(3) for n in (0, 1) for k in range(CURVES)]
    seen = {k: v["part_seen"] for k, v in exact.layers(C.OUT, NAME, things, over, bare=over).items()}
    print(min(seen.values()))
    assert min(seen.values()) > 0.75
    gap = exact.apart(C.OUT, NAME)
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump({"pairs": 3, "curvesOnEachMap": CURVES, "distanceM": spans, "smallestPartSeen": min(seen.values()), "gapToTheFriends_px": gap, "size_px": [S.W, S.H]}, f, indent=1)
    print("ok:blockout", NAME)
