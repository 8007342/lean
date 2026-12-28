"""Block-out for scene 1 of `ns-plane-max-spin`: a small peg stands in a cool corner; the warm patch drifts towards it.

    blender-python lean/art/tools/blockout_ns_plane_max_spin_scene_1.py OUT_DIR

The pool and its warm patch are those of the hero, a little later. Asserted: the peg is in cool water; the patch is nearer to it than in
the hero; the patch is not hotter than there and not smaller, because friction spreads it.

The layer is the patch with the peg. Under the patch lie cool tiles, so the bare layout shows one cool pool and no trace of the patch.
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
import courtyard as Y  # noqa: E402
import exact  # noqa: E402
import scene as S  # noqa: E402

NAME = "ns-plane-max-spin-scene-1"
CORNER, PEAK, WIDTH = Vector((-0.75, 0.33, 0)), 0.9, 0.18    # where the peg stands; the greatest warmth now (1 in the hero); the width now

EDGE = 0.06                                                  # a tile with more warmth than this belongs to the patch


def patch(tiles):
    """The warm tiles get names of their own, and a cool tile lies under each of them. Returns the names, the hottest first."""
    z, h, k = H.TOP - H.WATER - H.DEPTH, H.HX / H.NX - 0.004, H.HY / H.NY - 0.004
    warm = []
    for n, (_, w, x, y) in enumerate(tiles):
        if w > EDGE:
            o = bpy.data.objects[f"tile{n}"]
            o.name = f"patch{n}"
            o.location.z += 0.002
            cold = H.BLUE if (n // H.NY + n % H.NY) % 2 else H.BLUE_D
            C.poly(f"tile{n}", [(x - h, y - k, z + 0.001), (x + h, y - k, z + 0.001), (x + h, y + k, z + 0.001), (x - h, y + k, z + 0.001)], cold)
            warm.append((-w, o.name))
    assert 20 < len(warm) < len(tiles) / 2, "one patch in a cool pool"
    return [name for _, name in sorted(warm)]


def build():
    before, old = Vector(H.WARM), H.WIDTH
    now = Vector((-H.HX + 5.5 * H.T, H.HY - 4.5 * H.T, 0))   # exactly the middle of one tile
    H.WARM, H.WIDTH = now, WIDTH
    spread = H.warmth
    H.warmth = lambda x, y: PEAK * spread(x, y)
    C.start(False)
    H.room()
    tiles, hottest = H.pool()
    over = patch(tiles)
    water, bed = H.TOP - H.WATER, H.TOP - H.WATER - H.DEPTH
    C.tla((-1.03, 1.55, 0), 1.15, facing=8, aim_r=(20, 12, 0), aim_l=(20, 12, 0), tail=-50, head_tilt=8)
    Y.tail_out(1)
    foot, top = Vector((CORNER.x, CORNER.y, bed)), Vector((CORNER.x, CORNER.y, water + 0.09))
    S.capsule("peg", foot, top, 0.016, H.OAK_D)
    S.sphere("peg-knob", top, (0.024, 0.024, 0.024), H.CLOTH)
    C.mac((0.12, H.HY + H.RIM / 2, H.TOP), 0.48, facing=-30, aim_r=(74, -20, 0), aim_l=(18, 18, 0), mood="curious")
    far = lambda p: (p - CORNER).length
    print("patch", len(over), "tiles, warmth at the peg", round(H.warmth(CORNER.x, CORNER.y), 3), "distance", round(far(before), 2), "->", round(far(now), 2))
    assert foot.z < water < top.z, "the peg stands on the floor and comes out of the water"
    assert H.warmth(CORNER.x, CORNER.y) < 0.12, "a cool corner"
    assert far(now) < 0.6 * far(before), "nearer than before"
    assert PEAK < 1 and WIDTH > old, "not hotter than before, and a little wider"
    return round(far(before), 2), round(far(now), 2), over + ["peg", "peg-knob"]


if __name__ == "__main__":
    S.W, S.H = 1200, 750
    os.makedirs(C.OUT, exist_ok=True)
    was, now, over = build()
    bpy.context.scene.display.light_direction = Vector((0.1, 0.25, 0.96)).normalized()
    C.shot(NAME, (-0.18, -2.8, 2.4), (-0.18, 0.4, 0.52), 39)
    seen = {k: v["part_seen"] for k, v in exact.layers(C.OUT, NAME, [over[0], "peg", "peg-knob"], over, bare=over).items()}
    print(seen)
    assert min(seen[over[0]], seen["peg-knob"]) > 0.9, "the middle of the patch and the head of the peg are seen"
    assert seen["peg"] > 0.7, "only its own knob hides the top of the peg"
    gap = exact.apart(C.OUT, NAME)
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump({"warmPatches": 1, "pegs": 1, "tilesOfThePatch": len(over) - 2, "partSeen": seen, "greatestWarmthOverHero": PEAK, "distanceInTheHeroM": was, "distanceNowM": now, "gapToTheFriends_px": gap, "size_px": [S.W, S.H]}, f, indent=1)
    print("ok:blockout", NAME)
