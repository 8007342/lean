"""Block-out for scene-1 of `erdos-835`: one colour class is a Steiner system. Three seeds, and exactly one violet tray holds them all.

All 14 trays of the class for k = 4 are in the picture: 13 on the shelf, and the one that was found in Mācron's hands. Its place is empty.

    blender-python lean/art/tools/blockout_erdos_835_scene_1.py OUT_DIR [--draft]
"""
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import bpy  # noqa: E402
from mathutils import Vector  # noqa: E402
import blockout_classics as C  # noqa: E402
import courtyard as Y  # noqa: E402
import figures as F  # noqa: E402
import hero  # noqa: E402
import scene as S  # noqa: E402

import seed_trays as T  # noqa: E402

NAME, THREE = "erdos-835-scene-1", (1, 3, 4)


def build():
    blocks = T.system()
    hit = [i for i, b in enumerate(blocks) if set(THREE) <= set(b)]
    assert len(hit) == 1
    C.start(False)
    S.box("floor", (0, 0, -0.05), (30, 30, 0.1), (0.74, 0.70, 0.60), bevel=0)
    S.box("glass", (0, 2.2, 2.0), (30, 0.05, 6), (0.86, 0.90, 0.82), bevel=0)
    y, dx, wood = 0.62, 0.36, (0.56, 0.40, 0.28)
    levels = (1.18, 0.86, 0.54)
    for i, z in enumerate(levels):
        S.box(f"shelf{i}", (0, y + 0.03, z - 0.02), (5 * dx + 0.08, 0.20, 0.035), wood, bevel=0.006)
    for s in (-1, 1):
        S.box(f"shelf-side{s}", (s * (2.5 * dx + 0.05), y + 0.03, 0.72), (0.05, 0.22, 1.44), wood, bevel=0.008)
    trays, n = [], 0
    for row, z in enumerate(levels):
        cols = 5 if row < 2 else 4
        for c in range(cols):
            if n != hit[0]:
                trays += T.upright(f"tray{n}", (c - (cols - 1) / 2) * dx, y, z, blocks[n])
            n += 1
    C.tla((-1.42, 0.0, 0), 1.16, facing=18, tail=-70)
    print("hand left", Y.reach(1, (-0.92, -0.32, 0.62)))
    h = Y.world("tla-hand1")
    card = T.upright("card", h.x + 0.13, h.y - 0.05, h.z - 0.02, THREE, ribbon=False, wood=(0.93, 0.86, 0.72))
    C.mac((1.20, -0.10, 0), 0.74, facing=-16, mood="proud")
    g = Vector((0.98, -0.42, 0.24))
    picked = T.upright("picked", g.x, g.y, g.z, blocks[hit[0]])
    print("mac hands", Y.reach(-1, g + Vector((-0.10, 0.04, 0.05)), "mac"), Y.reach(1, g + Vector((0.14, 0.04, 0.05)), "mac"))
    every = trays + card + picked
    return {"held": [(1, "tla"), (-1, "mac"), (1, "mac")], "every": [n for n in every if "hole" not in n], "over": every, "bare": every, "least": {n: 0.0 if "hole" in n else 0.4 for n in every}, "out": {"traysOfTheClass": len(blocks), "traysOnTheShelf": 13, "seedsInEachTray": 4, "threeSeeds": THREE, "traysThatHoldThem": 1, "picked": blocks[hit[0]], "blocks": blocks}}


if __name__ == "__main__":
    C.SKY = (0.95, 0.90, 0.78)
    hero.run(NAME, build, ((0.0, -4.4, 1.35), (0.0, 0.2, 0.78), 37), (-0.6, -0.5, 0.65), size=hero.SCENE)
