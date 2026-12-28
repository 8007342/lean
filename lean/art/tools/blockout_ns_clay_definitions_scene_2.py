"""Block-out for scene 2 of `ns-clay-definitions`: four equal water levels in one box, four rising levels in the other.

    blender-python lean/art/tools/blockout_ns_clay_definitions_scene_2.py OUT_DIR

The level is the pressure. In the first box it repeats from compartment to compartment; in the second it climbs by the same step each time.
"""
import json
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bpy  # noqa: E402
from mathutils import Vector  # noqa: E402
import blockout_classics as C  # noqa: E402
import blockout_ns_clay_definitions_scene_1 as H  # noqa: E402  (scene 1: its workshop and colours)
import courtyard as yard  # noqa: E402
import exact  # noqa: E402
import scene as S  # noqa: E402

NAME = "ns-clay-definitions-scene-2"
CELL, WALLT, HIGH, DEEP = 0.19, 0.022, 0.4, 0.2
LEVELS = {"same": (-0.6, [0.19] * 4), "stairs": (0.33, [0.07, 0.15, 0.23, 0.31])}
WATER, SURFACE = (0.3, 0.62, 0.78), (0.55, 0.8, 0.9)


def box(name, xm, levels):
    w = 4 * CELL + 5 * WALLT
    z0 = H.TOP + WALLT
    y = -0.12
    S.box(f"{name}-floor", (xm, y, H.TOP + WALLT / 2), (w, DEEP, WALLT), H.PINE, bevel=0.003)
    S.box(f"{name}-back", (xm, y + DEEP / 2, z0 + HIGH / 2), (w, 0.012, HIGH), H.CLAY, bevel=0)
    for k in range(5):
        S.box(f"{name}-wall{k}", (xm - w / 2 + WALLT / 2 + k * (CELL + WALLT), y, z0 + HIGH / 2), (WALLT, DEEP, HIGH), H.PINE, bevel=0.003)
    for k, h in enumerate(levels):
        x = xm - w / 2 + WALLT + CELL / 2 + k * (CELL + WALLT)
        S.box(f"{name}-water{k}", (x, y, z0 + h / 2), (CELL, DEEP - 0.012, h), WATER, bevel=0)
        S.box(f"{name}-top{k}", (x, y, z0 + h + 0.002), (CELL, DEEP - 0.012, 0.004), SURFACE, bevel=0)


def build():
    C.start(False)
    H.workshop()
    for n, (x, levels) in LEVELS.items():
        box(n, x, levels)
    a, b = LEVELS["same"][1], LEVELS["stairs"][1]
    assert len(set(a)) == 1 and len(a) == 4, "four equal levels"
    assert len({round(q - p, 9) for p, q in zip(b, b[1:])}) == 1 and b[1] > b[0] and max(b) < HIGH, "four levels that climb by the same step"
    C.tla((-1.97, 0.9, 0), 0.92, facing=20, aim_r=(20, 10, 0), aim_l=(20, 10, 0), tail=58, head_tilt=9)      # beside the boxes, not behind them
    yard.tail_out(-1)
    C.mac((1.13, -0.1, H.TOP), 0.46, facing=-32, aim_r=(20, 16, 0), aim_l=(20, 16, 0), mood="curious")
    for o in bpy.data.objects:
        if o.name.startswith(("wtile", "jug", "shelf", "same", "stairs")):
            o.display.show_shadows = False
    return [o.name for o in bpy.data.objects if o.name.startswith(("same", "stairs"))]


if __name__ == "__main__":
    S.W, S.H = 1200, 750
    os.makedirs(C.OUT, exist_ok=True)
    over = build()
    C.SKY = H.WALL
    bpy.context.scene.display.light_direction = Vector((0.2, 0.2, 0.96)).normalized()
    C.shot(NAME, (-0.4, -3.2, 1.5), (-0.4, 0.05, 0.93), 33)
    ask = [f"{n}-water{k}" for n in LEVELS for k in range(4)]
    seen = {k: v["part_seen"] for k, v in exact.layers(C.OUT, NAME, ask, over, bare=over).items()}
    print(seen)
    gap = exact.apart(C.OUT, NAME)
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump({"boxes": 2, "compartmentsInEach": 4, "levelsM": {n: v[1] for n, v in LEVELS.items()}, "partSeen": seen, "gapToTheFriends_px": gap, "size_px": [S.W, S.H]}, f, indent=1)
    print("ok:blockout", NAME)
