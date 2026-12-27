"""Block-out for scene-1 of `reduction-to-np`: a short ribbon that stays whole, and a long one that is cut at the mark.

    blender-python lean/art/tools/blockout_reduction_to_np_scene_1.py OUT_DIR [--draft]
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

NAME, LEFT, MARK, SHORT, LONG = "reduction-to-np-scene-1", -0.92, 0.22, -0.10, 0.76


def build():
    assert LEFT < SHORT < MARK < LONG
    C.start(False)
    R.room((0.86, 0.80, 0.68), (0.52, 0.42, 0.33))
    top = R.desk("table", 0.0, 0.0, 2.9, 1.1, 0.70)
    z, w, dots = top + 0.012, 0.125, []
    S.box("mark", (MARK, 0.0, top + 0.003), (0.03, 1.1, 0.008), R.BRASS, bevel=0)
    PLUM, PINK = (0.56, 0.28, 0.46), (0.97, 0.92, 0.80)

    def ribbon(name, x0, x1, y, turn=0.0, shift=(0, 0), first=0):
        c, s = math.cos(math.radians(turn)), math.sin(math.radians(turn))
        m = Vector(((x0 + x1) / 2 + shift[0], y + shift[1], z))
        S.box(name, m, (x1 - x0, w, 0.006), PLUM, rot=(0, 0, turn), bevel=0)
        n, k = first, 0
        while x0 + 0.05 + 0.075 * k < x1 - 0.03:
            a, b = x0 + 0.05 + 0.075 * k - (x0 + x1) / 2, (0.028 if n % 2 else -0.028)
            if n % 5 != 3:
                S.cyl(f"dot-{name}{n}", (m.x + c * a - s * b, m.y + s * a + c * b, z + 0.005), 0.0145, 0.004, PINK, verts=20)
                dots.append(f"dot-{name}{n}")
            n, k = n + 1, k + 1
        return name
    parts = [ribbon("short", LEFT, SHORT, 0.10), ribbon("kept", LEFT, MARK, -0.24), ribbon("rest", MARK, LONG, -0.24, -13, (0.10, -0.03), 4)]
    kept = MARK - LEFT
    assert abs(kept - (bpy.data.objects["kept"].dimensions.x)) < 1e-4, "the kept part is as long as the way to the mark"
    C.mac((MARK + 0.40, 0.22, top), 0.58, facing=-12, aim_r=(70, 6, 0), aim_l=(20, 14, 0))
    h = Y.world("mac-hand_r")
    steel, piv = (0.74, 0.77, 0.81), h + Vector((-0.07, -0.07, 0.06))
    for i, tip in enumerate((piv + Vector((-0.17, -0.05, 0.10)), piv + Vector((-0.19, -0.05, 0.0)))):    # the scissors, open, in his hand
        d = (tip - piv).normalized()
        k = d.cross(Vector((0, 1, 0))).normalized() * 0.018
        Y.mesh(f"blade{i}", [tuple(piv - k), tuple(piv + k), tuple(tip)], [(0, 1, 2)], steel, 0.008)
        g = piv - d * 0.085
        S.capsule(f"grip-arm{i}", piv, g, 0.009, steel)
        C.torus(f"grip{i}", g - d * 0.03, 0.03, 0.009, (0.78, 0.30, 0.20), rot=(90, 0, 0))
    S.sphere("pivot", piv + Vector((0, -0.01, 0)), (0.013,) * 3, R.BRASS)
    every = parts + ["mark"] + dots
    return {"every": every, "least": {"mark": 0.5}, "out": {"ribbons": 2, "piecesOfTheSecond": 2, "lengthOfTheShort": round(SHORT - LEFT, 3), "wayToTheMark": round(kept, 3), "keptPart": round(kept, 3), "rest": round(LONG - MARK, 3)}}


if __name__ == "__main__":
    hero.run(NAME, build, ((0.0, -2.3, 2.15), (0.0, 0.03, 0.80), 43), (-0.3, -0.5, 0.8), size=hero.SCENE)
