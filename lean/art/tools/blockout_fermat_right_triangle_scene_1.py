"""Block-out for scene-1 of `fermat-right-triangle`: divide out what the sides share, and the shape stays.

The large triangle has the sides 12, 16 and 20, the small one 3, 4 and 5, both in one scale. If x and y share the factor d = 2, then all three sides y^2, z and x^2 of the
triangle of the page share d^2 = 4. The lines on the large one cut off three strips of equal width, and what stays is the small one.

    blender-python lean/art/tools/blockout_fermat_right_triangle_scene_1.py OUT_DIR [--draft]
"""
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import bpy  # noqa: E402,F401  (before mathutils)
from mathutils import Vector  # noqa: E402
import blockout_classics as C  # noqa: E402
import courtyard as Y  # noqa: E402
import hero  # noqa: E402
import scene as S  # noqa: E402
import postroom as R  # noqa: E402


NAME, SMALL, K, U = "fermat-right-triangle-scene-1", (4, 3, 5), 4, 0.066
OAK, PALE, LINE = (0.80, 0.60, 0.38), (0.96, 0.84, 0.62), (0.45, 0.30, 0.18)


def build():
    a, b, c = SMALL
    large = tuple(K * s for s in SMALL)
    assert a * a + b * b == c * c and math.gcd(*SMALL) == 1 and math.gcd(*large) == K == 2 ** 2
    C.start(False)
    R.room((0.62, 0.50, 0.38), (0.50, 0.38, 0.28))
    h = R.desk("bench", 0.0, 0.05, 3.3, 1.45, 0.60, (0.40, 0.27, 0.18))
    x0, y0, t = -0.92, -0.52, 0.05
    tri = lambda n, x, y, k, z, e, col: Y.prism(n, [(x, y), (x + k * a * U, y), (x, y + k * b * U)], h + z, h + z + e, col, bevel=0.003).name
    big = tri("large", x0, y0, K, 0.0, t, OAK)
    corner = tri("corner", x0, y0, 1, t + 0.0005, 0.002, PALE)
    lines = []
    for k in range(1, K):                                   # each strip has the same width, and each line the same slant
        lines.append(S.capsule(f"line{k}", (x0 + k * a * U, y0, h + t + 0.001), (x0, y0 + k * b * U, h + t + 0.001), 0.0055, LINE).name)
    small = tri("small", 0.46, y0 + 0.02, 1, 0.0, t, PALE)
    p = Vector((x0 + 1.72 * a * U + 0.04, y0 + (K - 1.72) * b * U + 0.05, h))      # the plane, along the long side
    turn = -math.degrees(math.atan2(b, a))
    S.box("plane", p + Vector((0, 0, 0.055)), (0.32, 0.085, 0.09), (0.55, 0.33, 0.20), rot=(0, 0, turn), bevel=0.012)
    S.capsule("plane-grip", p + Vector((0.04, -0.03, 0.09)), p + Vector((0.055, -0.04, 0.19)), 0.022, (0.72, 0.42, 0.22))
    S.box("plane-iron", p + Vector((-0.03, 0.02, 0.12)), (0.05, 0.06, 0.07), (0.62, 0.66, 0.72), rot=(0, 0, turn), bevel=0.004)
    C.mac((p.x + 0.27, p.y + 0.12, h), 0.56, facing=-34, aim_l=(20, 14, 0), mood="happy")
    print("mac hand", Y.reach(-1, p + Vector((0.075, -0.035, 0.20)), "mac"))
    C.tla((0.98, 1.02, 0), 1.08, facing=-22, tail=66)
    Y.apron((0.50, 0.31, 0.19), (0.62, 0.42, 0.28))
    Y.look_down(-8)
    every = [big, corner, small] + lines
    tool = ["plane", "plane-grip", "plane-iron"]
    return {"every": every, "over": every + tool, "bare": every + tool, "held": [(-1, "mac")],
            "out": {"large": [16, 12, 20], "small": [4, 3, 5], "shared": K, "d": 2, "strips": K - 1}}


if __name__ == "__main__":
    hero.run(NAME, build, ((0.0, -2.35, 3.05), (0.0, 0.31, 0.66), 36), (-0.45, -0.45, 0.8), size=hero.SCENE)
