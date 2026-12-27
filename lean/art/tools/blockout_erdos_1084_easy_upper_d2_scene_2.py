"""Block-out for scene-2 of `erdos-1084-easy-upper-d2`: two pots in one slice, both beside the pot at the tip. There is no room for the second.

Both centres are one unit from the tip, and 40 degrees apart. So they are 2 sin 20 = 0.684 units from each other. The second pot does not go down between the
others: it stands on their edges. The red stick, one unit long, lies on the two seedlings at the centres and goes past the second.

    blender-python lean/art/tools/blockout_erdos_1084_easy_upper_d2_scene_2.py OUT_DIR [--draft]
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

NAME, R, PH, TIP, ANGLES = "erdos-1084-easy-upper-d2-scene-2", 0.17, 0.12, (0.0, -0.36), (110, 70)


def build():
    assert all(60 <= a < 120 for a in ANGLES), "both in the middle slice"
    P.start()
    r = 0.92
    marks = [P.slice_(1, TIP, r), P.rib("rib60", TIP, 60, r), P.rib("rib120", TIP, 120, r)]
    at = [Vector((TIP[0] + 2 * R * math.cos(math.radians(a)), TIP[1] + 2 * R * math.sin(math.radians(a)))) for a in ANGLES]
    dist = (at[0] - at[1]).length / (2 * R)
    assert abs(dist - 2 * math.sin(math.radians(20))) < 1e-6 and dist < 1, "closer than 1"      # Blender's vectors have single precision
    tip = P.pot("tip", *TIP, R, PH)
    first = P.pot("first", *at[0], R, PH)
    second = P.pot("second", *at[1], R, PH, P.TOP + PH + 0.002)
    C.mac((0.62, 0.02, P.TOP), 0.50, facing=-40, aim_l=(20, 14, 0), mood="puzzled")
    print("mac hand", Y.reach(-1, (at[1].x + R, at[1].y, P.TOP + 1.7 * PH), "mac"))
    C.tla((-0.80, 0.98, 0), 1.14, facing=18, tail=-70)
    Y.apron((0.42, 0.58, 0.44), (0.34, 0.50, 0.38))
    Y.look_down(-6)
    a, b = (Vector((q.x, q.y, P.TOP + z + 0.072)) for q, z in zip(at, (PH, 2 * PH + 0.002)))      # the stick lies on the two seedlings
    assert (b - a).length < 2 * R, "the stick goes past the second"
    S.capsule("unit", a, a + 2 * R * (b - a).normalized(), 0.011, (0.80, 0.30, 0.26))
    print("hand left", Y.reach(1, a + Vector((-0.03, 0.03, 0.02))))
    every = tip + first + second + ["unit"]
    return {"every": every, "over": every + marks, "bare": every + marks, "least": {n: 0.0 for n in every} | {"tip-rim": 0.25, "first-rim": 0.15, "second-rim": 0.25, "unit": 0.6, "second-bud": 0.2, "first-bud": 0.2},
            "out": {"pots": 3, "potsInTheSlice": 2, "distanceOfTheirCentresInUnits": round(dist, 3), "unitStickInPotWidths": 1}}


if __name__ == "__main__":
    C.SKY = (0.80, 0.90, 0.86)
    hero.run(NAME, build, ((0.0, -2.75, 2.75), (0.0, 0.20, 0.64), 39), (-0.4, -0.2, 0.9), size=hero.SCENE)
