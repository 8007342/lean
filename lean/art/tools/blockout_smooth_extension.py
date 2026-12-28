"""Block-out for the hero of `smooth-extension`: one garden walk, grey up to a line and yellow after it, and no kink.

The walk is one analytic curve with one width, which only changes its colour at the line. So every derivative goes on across it.

    blender-python lean/art/tools/blockout_smooth_extension.py OUT_DIR [--draft]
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

NAME, WIDE, CUT, N = "smooth-extension", 0.62, 0.12, 160
GREY, YELLOW, CHALK = (0.66, 0.66, 0.66), (0.92, 0.77, 0.40), (0.98, 0.98, 0.95)


def curve(t):
    """Place and direction of the middle of the walk."""
    y, dy = -0.62 + 0.34 * math.sin(0.95 * t + 0.15), 0.34 * 0.95 * math.cos(0.95 * t + 0.15)
    return Vector((t, y)), Vector((1, dy)).normalized()


def band(name, t0, t1, z, h, colour, n=N):
    v = []
    for i in range(n + 1):
        p, d = curve(t0 + (t1 - t0) * i / n)
        m = Vector((-d.y, d.x)) * WIDE / 2
        assert abs((p + m - (p - m)).length - WIDE) < 1e-6, "one width"
        v += [(*(p + m), z), (*(p - m), z), (*(p + m), z + h), (*(p - m), z + h)]
    f = []
    for i in range(n):
        a, b = 4 * i, 4 * i + 4
        f += [(a + 2, a + 3, b + 3, b + 2), (a, a + 2, b + 2, b), (a + 3, a + 1, b + 1, b + 3)]
    Y.mesh(name, v, f + [(0, 1, 3, 2), (4 * n + 1, 4 * n, 4 * n + 2, 4 * n + 3)], colour)
    return name


def build():
    C.start(False)
    S.box("grass", (0, 8, -0.1), (50, 30, 0.2), (0.60, 0.74, 0.44), bevel=0)
    S.box("hedge", (0, 4.6, 0.55), (40, 0.7, 1.1), (0.40, 0.56, 0.34), bevel=0.05)
    old, new = band("walk-old", -4.5, CUT, 0.0, 0.03, GREY), band("walk-new", CUT, 4.5, 0.0, 0.03, YELLOW)
    a, b = (bpy.data.objects[n].data.vertices for n in (old, new))
    assert all((a[4 * N + k].co - b[k].co).length < 1e-6 for k in range(4)), "the yellow walk begins exactly where the grey one ends"
    line = band("line", CUT - 0.022, CUT + 0.022, 0.030, 0.004, CHALK, 2)
    Y.plants([(-0.1, 3.3, 0.24, 9), (2.8, 2.9, 0.26, 9)])
    C.tla((-1.22, 0.86, 0), 1.18, facing=18)
    Y.tail_out(-1)
    Y.look_down(4)
    C.mac((1.18, 0.62, 0), 0.60, facing=-24, aim_r=(20, 14, 0), aim_l=(20, 14, 0), mood="proud")
    every = [old, new, line]
    return {"gap": 40, "every": every, "least": {n: 0.3 for n in every},
            "out": {"walks": 1, "widthM": WIDE, "curve": "y = 0.34 sin(0.95 x + 0.15) - 0.62, on both sides of the line", "lines": 1}}


if __name__ == "__main__":
    C.SKY = (0.82, 0.90, 0.94)
    hero.run(NAME, build, ((0.0, -4.4, 2.65), (0.0, 0.10, 0.36), 38, False), (-0.6, -0.3, 0.75))
