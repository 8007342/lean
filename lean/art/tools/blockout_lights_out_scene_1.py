"""Block-out for scene-1 of `lights-out`: only the lamp (0, 1) is lit. It is in the first quiet set, so the count of this set is 1, an odd number.

The wall is that of the hero. The set is read from `patterns5` in lean/LeanBoard/Defs/LightsOut.lean, and tried here: pressing all of it changes nothing.

    blender-python lean/art/tools/blockout_lights_out_scene_1.py OUT_DIR [--draft]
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
import hero  # noqa: E402
import scene as S  # noqa: E402


import re  # noqa: E402

import blockout_lights_out as L  # noqa: E402

NAME, LAMP, RIM = "lights-out-scene-1", (0, 1), (0.30, 0.78, 0.74)


def sets():
    src = open(os.path.join(HERE, "../../LeanBoard/Defs/LightsOut.lean")).read()
    rows = re.findall(r"\[([01](?:, [01]){4})\]", src.split("def patterns5")[1].split("/--")[0])
    assert len(rows) == 10
    Q = [{(r, c) for r in range(5) for c, v in enumerate(rows[5 * k + r].split(", ")) if v == "1"} for k in (0, 1)]
    for q in Q:
        lit = set()
        for p in q:
            lit = L.press(lit, p)
        assert not lit, "a quiet set: pressing all of it changes nothing"
    assert len(Q[0]) == 16 and LAMP in Q[0] and LAMP not in Q[1]
    return Q


def build():
    Q = sets()
    L.check_numbers = lambda: {LAMP}
    lit, niches, lamps = L.build()
    for n in ("finger", "finger-tip"):
        bpy.data.objects.remove(bpy.data.objects[n])
    bpy.data.objects["mac-arm_l"].rotation_euler = (math.radians(-20), 0, math.radians(18))
    to = Vector((-1.02, 0.30, 0.34)) - bpy.data.objects["drum-red"].location
    for n in ("drum-stick", "drum-red", "drum-white"):      # the drum stands in a small wooden foot
        bpy.data.objects[n].location += to
    S.box("drum-foot", (-1.02, 0.30, 0.02), (0.15, 0.11, 0.04), (0.50, 0.33, 0.20), bevel=0.008)
    bpy.data.objects["tla-arm_r"].rotation_euler = (math.radians(-20), math.radians(14), 0)
    bpy.data.objects["tla-root"].location.x += 0.07
    bpy.data.objects["mac-root"].location.y -= 0.12
    rims = []
    for r, c in sorted(Q[0]):
        x, z = L.at(r, c)
        rims.append(Y.front(f"rim{r}{c}", L.arch(x, z, 0.318, 0.358), L.WY - 0.008, L.WY + 0.05, RIM).name)
    drum = ["drum-stick", "drum-red", "drum-white", "drum-foot"]
    every = rims + niches + lamps
    return {"every": rims + lamps, "over": every + drum, "bare": every + drum, "gap": 40, "least": {n: 0.15 for n in rims},
            "out": {"niches": 25, "lit": sorted(lit), "rims": len(rims), "set": sorted(Q[0]), "litInTheSet": len(lit & Q[0]), "sideOfTheDrum": "red, odd"}}


if __name__ == "__main__":
    hero.run(NAME, build, ((0.16, -5.2, 1.62), (0.16, 1.0, 1.17), 47, False), (-0.3, -0.6, 0.7), size=hero.SCENE)
