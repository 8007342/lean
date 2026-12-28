"""Block-out for the hero of `p-in-np`: Mācron answers on the beads and shows one green token. The sealed envelope is not needed.

    blender-python lean/art/tools/blockout_p_in_np.py OUT_DIR [--draft]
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
import postroom as R  # noqa: E402

NAME = "p-in-np"


def build():
    C.start(False)
    R.room((0.60, 0.62, 0.48), (0.46, 0.36, 0.27))
    R.holes(-1.62, 1.02, 12, 5)
    h = R.desk("desk", 0.0, 0.0, 2.5, 0.95, 0.72, (0.50, 0.52, 0.32))
    R.lamp(1.02, 0.22, h, (0.20, 0.46, 0.30))
    C.tla((-0.72, 0.80, 0), 1.42, facing=14, aim_r=(20, 14, 0), tail=66)
    Y.look_down(-2)
    print("hands left", Y.reach(1, (-0.52, 0.30, h + 0.08)))
    env = R.envelope("envelope", -0.86, -0.24, h, -14)
    x0, x1, y, beads = 0.02, 0.62, -0.12, []                # the bead frame stands before Mācron
    for s, x in ((0, x0), (1, x1)):
        S.box(f"frame{s}", (x, y, h + 0.12), (0.03, 0.05, 0.24), R.WOOD_D, bevel=0.005)
    for s, z in ((0, 0.015), (1, 0.235)):
        S.box(f"frame-h{s}", ((x0 + x1) / 2, y, h + z), (x1 - x0 + 0.03, 0.05, 0.03), R.WOOD_D, bevel=0.005)
    for r, left in enumerate((4, 1, 3)):
        z = h + 0.065 + 0.06 * r
        S.capsule(f"wire{r}", (x0, y, z), (x1, y, z), 0.005, (0.45, 0.42, 0.40))
        for i in range(7):
            x = x0 + 0.05 + 0.052 * i if i < left else x1 - 0.05 - 0.052 * (6 - i)
            S.sphere(f"bead{r}{i}", (x, y, z), (0.024, 0.024, 0.026), R.BRASS if r % 2 == 0 else (0.72, 0.36, 0.20))
            beads.append(f"bead{r}{i}")
    C.mac((0.32, 0.20, h), 0.62, facing=-6, aim_r=(6, 14, 0))
    print("mac hand", Y.reach(1, (0.66, 0.12, h + 0.36), "mac"))
    p = Y.world("mac-hand_l")
    o = S.cyl("token", p + Vector((0.035, -0.012, 0.070)), 0.075, 0.02, (0.22, 0.66, 0.34), verts=40)
    o.rotation_euler = (math.radians(82), 0, 0)
    every = env + ["token"] + beads
    return {"every": every, "held": [(1, "mac")], "least": {"envelope": 0.2, "envelope-flap": 0.4}, "out": {"envelopes": 1, "tokens": 1, "beads": len(beads), "desks": 1}}


if __name__ == "__main__":
    hero.run(NAME, build, ((0.0, -3.9, 2.0), (0.0, 0.2, 1.05), 44), (-0.3, -0.5, 0.8))
