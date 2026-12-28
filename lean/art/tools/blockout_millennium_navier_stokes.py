"""Block-out for the picture of the Navier–Stokes page: a far river that runs into a haze. What is behind the haze is not shown.

The river is unbroken as far as one sees it. It is one ribbon and ends inside the haze, so the picture has neither calm water nor a fall there.

    blender-python lean/art/tools/blockout_millennium_navier_stokes.py OUT_DIR [--draft]
"""
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bpy  # noqa: E402,F401  (before mathutils)
from mathutils import Vector  # noqa: E402
import courtyard as Y  # noqa: E402
import lookout as L  # noqa: E402
import scene as S  # noqa: E402

NAME, WATER, NEAR = "millennium-navier-stokes", (0.42, 0.62, 0.78), (0.74, 0.82, 0.78)


def build():
    L.ground()
    mid = lambda t: Vector((-6 + 15 * t + 5.5 * math.sin(2.6 * math.pi * t), 26 + 72 * t))
    v, n = [], 80
    for i in range(n + 1):
        t = i / n
        p, d = mid(t), (mid(t + 1e-3) - mid(t - 1e-3)).normalized()
        s = Vector((-d.y, d.x)) * (3.0 + 1.6 * t)
        v += [(p.x + s.x, p.y + s.y, L.LAND + 0.02), (p.x - s.x, p.y - s.y, L.LAND + 0.02)]
    river = []
    for i in range(n):                                      # the water takes the tone of the haze, so that one sees no end and no edge
        k = min(1.0, max(0.0, (i / n - 0.38) / 0.36))
        river.append(Y.mesh(f"river{i}", v[2 * i:2 * i + 4], [(0, 1, 3, 2)], tuple(round(a + (b - a) * k, 3) for a, b in zip(WATER, NEAR))))
    bpy.ops.object.select_all(action="DESELECT")
    for o in river:
        o.select_set(True)
    bpy.context.view_layer.objects.active = river[0]
    bpy.ops.object.join()
    river[0].name = "river"
    k = 2 * round(0.42 * n)                                 # its near part once more, for the painter: there the layer has faded out, above the wall
    Y.mesh("river-near", [(x, y, z - 0.01) for x, y, z in v[:k + 2]], [(i, i + 1, i + 3, i + 2) for i in range(0, k, 2)], WATER)
    for i, (x, y, r, h) in enumerate(((-27, 62, 17, 9), (-44, 72, 20, 12), (35, 64, 15, 9), (49, 74, 20, 12))):
        S.sphere(f"rise{i}", (x, y, L.LAND - 1), (r, 10, h), ((0.56, 0.68, 0.60), (0.60, 0.71, 0.70))[i % 2])
    L.flat("haze-low", [(-90, 62), (90, 62), (90, 90), (-90, 90)], NEAR, 0.005)      # the haze begins here, so the river fades inside it
    haze = L.mist("haze", 86, 104, 1.6, 17.0, NEAR, (0.87, 0.91, 0.93))
    end = mid(1)
    assert end.y > 90, "the river ends inside the haze"
    L.friends((6, 60, L.LAND))
    assert haze                                             # it is not in the layer: soft mist is for the painter
    return {"every": ["river"], "over": ["river"], "bare": ["river"], "least": {"river": 0.2}, "out": {"rivers": 1, "endsInTheHaze": True, "behindTheHaze": "not shown"}}


if __name__ == "__main__":
    L.run(NAME, build, fade=[(478, 540), (655, 615)])
