"""Block-out for scene 1 of `ns-plane-max-spin`: Tlatoāni holds one finger into a cool corner; the warm patch drifts towards it.

    blender-python lean/art/tools/blockout_ns_plane_max_spin_scene_1.py OUT_DIR

The pool and its warm patch are those of the hero, a little later. Asserted: the finger is in cool water; the patch is nearer to it than in
the hero; the patch is not hotter than there and not smaller, because friction spreads it.
"""
import json
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bpy  # noqa: E402
from mathutils import Vector  # noqa: E402
import blockout_classics as C  # noqa: E402
import blockout_ns_plane_max_spin as H  # noqa: E402  (the hero: its pool and room)
import scene as S  # noqa: E402

NAME = "ns-plane-max-spin-scene-1"
CORNER, PEAK, WIDTH = Vector((-0.75, 0.33, 0)), 0.9, 0.18    # where the finger dips in; the greatest warmth now (1 in the hero); the width now


def build():
    before, old = Vector(H.WARM), H.WIDTH
    now = Vector((-H.HX + 5.5 * H.T, H.HY - 4.5 * H.T, 0))   # exactly the middle of one tile
    H.WARM, H.WIDTH = now, WIDTH
    spread = H.warmth
    H.warmth = lambda x, y: PEAK * spread(x, y)
    C.start(False)
    H.room()
    tiles, hottest = H.pool()
    water, bed = H.TOP - H.WATER, H.TOP - H.WATER - H.DEPTH
    C.tla((-0.9, 0.95, 0), 1.15, facing=8, aim_r=(20, 12, 0), aim_l=(54, 4, 0), tail=-50, head_tilt=8)
    h = H.world("tla-hand1")
    for o in bpy.data.objects:                               # the hand comes over its place in the corner
        if o.name.startswith("tla") and o.parent is None:
            o.location += Vector((CORNER.x - h.x, CORNER.y + 0.03 - h.y, 0))
    h = H.world("tla-hand1")
    tip = Vector((CORNER.x + 0.02, CORNER.y - 0.01, bed + 0.012))
    S.capsule("finger", h, tip, 0.019, C.F.PINK)
    C.mac((0.12, H.HY + H.RIM / 2, H.TOP), 0.48, facing=-30, aim_r=(74, -20, 0), aim_l=(18, 18, 0), mood="curious")
    far = lambda p: (p - CORNER).length
    print("hand", [round(v, 2) for v in h], "warmth at the finger", round(H.warmth(CORNER.x, CORNER.y), 3), "distance", round(far(before), 2), "->", round(far(now), 2))
    assert tip.z < water < h.z, "the finger is in the water, the hand is not"
    assert H.warmth(CORNER.x, CORNER.y) < 0.12, "a cool corner"
    assert far(now) < 0.6 * far(before), "nearer than before"
    assert PEAK < 1 and WIDTH > old, "not hotter than before, and a little wider"
    return round(far(before), 2), round(far(now), 2)


if __name__ == "__main__":
    S.W, S.H = 1200, 750
    os.makedirs(C.OUT, exist_ok=True)
    was, now = build()
    bpy.context.scene.display.light_direction = Vector((0.1, 0.25, 0.96)).normalized()
    C.shot(NAME, (-0.18, -2.8, 2.4), (-0.18, 0.4, 0.52), 39)
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump({"warmPatches": 1, "fingers": 1, "greatestWarmthOverHero": PEAK, "distanceInTheHeroM": was, "distanceNowM": now, "size_px": [S.W, S.H]}, f, indent=1)
    print("ok:blockout", NAME)
