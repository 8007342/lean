"""Block-out for the hero of `reduction-to-np`: a long ribbon is cut at the brass mark, and the slot in the wall is as wide as the part that counts.

    blender-python lean/art/tools/blockout_reduction_to_np.py OUT_DIR [--draft]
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

NAME, LEFT, RIGHT, MARK, YR = "reduction-to-np", -1.18, 1.02, 0.14, -0.14


def build():
    assert LEFT < MARK < RIGHT, "the ribbon reaches beyond the mark"
    allowed = MARK - LEFT
    C.start(False)
    R.room((0.86, 0.80, 0.68), (0.52, 0.42, 0.33))
    h = R.desk("table", 0.0, 0.0, 3.0, 0.85, 0.74)
    S.box("slot-frame", (-0.52, R.BACK - 0.02, 1.52), (allowed + 0.12, 0.06, 0.24), R.BRASS, bevel=0.01)
    S.box("slot", (-0.52, R.BACK - 0.055, 1.52), (allowed, 0.02, 0.12), (0.10, 0.08, 0.08), bevel=0)
    S.box("mark", (MARK, 0.0, h + 0.003), (0.035, 0.85, 0.008), R.BRASS, bevel=0)
    z = h + 0.075
    S.box("ribbon", ((LEFT + RIGHT) / 2, YR, z), (RIGHT - LEFT, 0.115, 0.006), (0.56, 0.28, 0.46), bevel=0)
    for n, x in (("block-a", LEFT + 0.09), ("block-b", -0.42)):            # two small blocks carry the ribbon, so that a blade fits under it
        S.box(n, (x, YR, h + 0.035), (0.09, 0.16, 0.07), R.WOOD_D, bevel=0.006)
    dots = []
    for i in range(27):
        if (i * 5) % 7 == 3:
            continue
        x = LEFT + 0.07 + 0.08 * i
        if abs(x - MARK) < 0.03 or x > RIGHT - 0.13:
            continue
        S.cyl(f"dot{i}", (x, YR + (0.026 if i % 2 else -0.026), z + 0.005), 0.013, 0.004, (0.97, 0.92, 0.80), verts=20)
        dots.append(f"dot{i}")
    C.tla((1.12, 0.66, 0), 1.40, facing=-16, tail=66)
    Y.look_down(-2)
    print("hands left", Y.reach(-1, (RIGHT - 0.05, YR + 0.03, z + 0.05)))
    body = bpy.data.objects["tla-head"]
    F.blob("cap", body, (0, 0.02, 0.175), (0.275, 0.245, 0.15), (0.30, 0.42, 0.48))
    C.mac((MARK, 0.27, h), 0.60, facing=0, aim_r=(74, -4, 0), aim_l=(74, -4, 0))
    a, b = Y.world("mac-hand_r"), Y.world("mac-hand_l")
    piv, steel = Vector((MARK, YR + 0.085, z + 0.004)), (0.74, 0.77, 0.81)
    up, down = Vector((MARK, YR - 0.16, z + 0.15)), Vector((MARK, YR - 0.16, z - 0.05))
    blades = []
    for n, tip, w in (("blade-up", up, 0.028), ("blade-down", down, 0.024)):       # two blades, half closed, exactly over the mark
        d = (tip - piv).normalized()
        k = Vector((0, -d.z, d.y)) * w
        Y.mesh(n, [tuple(piv - k + Vector((s * 0.006, 0, 0))) for s in (-1, 1)] + [tuple(piv + k + Vector((s * 0.006, 0, 0))) for s in (-1, 1)] + [tuple(tip + Vector((s * 0.006, 0, 0))) for s in (-1, 1)],
               [(0, 1, 5, 4), (3, 2, 4, 5), (0, 4, 2), (1, 3, 5), (0, 2, 3, 1)], steel)
        blades.append(n)
    S.sphere("pivot", piv + Vector((0, 0, 0.01)), (0.018,) * 3, R.BRASS)
    for n, p in (("grip-r", a), ("grip-l", b)):
        q = p + Vector((0, -0.03, 0))
        S.capsule(f"{n}-arm", piv, q, 0.010, steel)
        C.torus(n, q, 0.036, 0.010, (0.78, 0.30, 0.20), rot=(60, 0, 0))
    every = ["ribbon", "mark", "slot"] + blades + dots
    return {"every": every, "over": every + ["pivot"], "bare": ["ribbon", "slot"] + dots + ["pivot"] + blades, "least": {"mark": 0.35, "blade-down": 0.1, "slot": 0.5},
            "out": {"ribbons": 1, "marks": 1, "fromTheEndToTheMark": round(allowed, 3), "ribbonLength": round(RIGHT - LEFT, 3), "slotWidth": round(allowed, 3), "dots": len(dots)}}


if __name__ == "__main__":
    hero.run(NAME, build, ((0.0, -3.8, 2.75), (0.0, 0.2, 0.98), 42), (-0.3, -0.5, 0.8))
