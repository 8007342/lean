"""Block-out for scene-1 of `erdos-1084-easy-upper-d2`: "upwards" from one pot is cut into three equal slices.

A slice holds its first direction and not its last, as on the page: so the sticks lie at 0, 60 and 120 degrees, and the level line on the left, at 180 degrees, has none.

    blender-python lean/art/tools/blockout_erdos_1084_easy_upper_d2_scene_1.py OUT_DIR [--draft]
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

import pot_bench as P  # noqa: E402

NAME, R, TIP, RIBS = "erdos-1084-easy-upper-d2-scene-1", 0.13, (0.0, -0.30), (0, 60, 120)


def build():
    P.start()
    r = 0.80
    slices = [P.slice_(k, TIP, r) for k in range(3)]
    ribs = [P.rib(f"rib{d}", TIP, d, r) for d in RIBS]
    pot = P.pot("pot", *TIP, R, 0.10)
    a = math.radians(30)
    C.mac((TIP[0] + 0.98 * math.cos(a), TIP[1] + 0.98 * math.sin(a), P.TOP), 0.46, facing=-46, aim_r=(20, 14, 0), aim_l=(20, 14, 0), mood="curious")
    bpy.data.objects["mac-body"].rotation_euler.x += math.radians(12)
    C.tla((-0.86, 0.98, 0), 1.24, facing=16, tail=-70)
    Y.apron((0.42, 0.58, 0.44), (0.34, 0.50, 0.38))
    Y.look_down(-6)
    print("hand left", Y.reach(1, (-0.50, 0.58, 0.66)))
    S.capsule("unit", (TIP[0] - R, TIP[1] - 0.24, P.TOP + 0.012), (TIP[0] + R, TIP[1] - 0.24, P.TOP + 0.012), 0.012, (0.80, 0.30, 0.26))      # the unit: exactly one pot wide
    every = slices + ribs + pot
    return {"every": every, "over": every + ["unit"], "bare": slices + ribs + ["unit"], "least": {n: 0.0 for n in pot} | {"pot-rim": 0.25, "pot-bud": 0.5},
            "out": {"slices": 3, "degreesEach": 60, "ribsAtDegrees": RIBS, "unitStickInPotWidths": 1}}


if __name__ == "__main__":
    C.SKY = (0.80, 0.90, 0.86)
    hero.run(NAME, build, ((0.0, -2.75, 2.95), (0.0, 0.20, 0.55), 37), (-0.4, -0.2, 0.9), size=hero.SCENE)
