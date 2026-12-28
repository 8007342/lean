"""Block-out for the picture of the Poincaré page: a far round hill with one closed loop of rope on it, drawn tight to a small ring. The gate of the garden is open.

This is the only one of the seven with a way that leads there, for it is the only one that counts as solved. Others have solved it, and the friends are still at the lookout.

    blender-python lean/art/tools/blockout_millennium_poincare.py OUT_DIR [--draft]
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

NAME, X0, Y0, R, GATE = "millennium-poincare", 3.2, 52.0, 10.0, 0.55
HILL, PATH, ROPE, WOOD = (0.50, 0.67, 0.44), (0.90, 0.83, 0.66), (0.80, 0.36, 0.20), (0.50, 0.34, 0.22)


def build():
    L.ground(gate=GATE)
    hill = Y.lathe("hill", (X0, Y0, L.LAND), [(R * math.cos(math.pi * i / 80), R * math.sin(math.pi * i / 80)) for i in range(41)], HILL, 128).name
    bpy.context.view_layer.update()
    mid = Vector((-0.22, -0.72, 0.66)).normalized()         # the middle of the ring, on our side of the hill
    a = mid.cross(Vector((0, 0, 1))).normalized()
    b, w, n = mid.cross(a), math.radians(6.5), 64
    c = Vector((X0, Y0, L.LAND))
    P = [c + (R + 0.10) * (math.cos(w) * mid + math.sin(w) * (math.cos(2 * math.pi * i / n) * a + math.sin(2 * math.pi * i / n) * b)) for i in range(n)]
    rope = [S.capsule(f"rope{i}", P[i], P[(i + 1) % n], 0.26, ROPE).name for i in range(n)]
    way = lambda t: Vector((GATE + (8.0 - GATE) * t + 3.2 * math.sin(1.7 * math.pi * t), 1.0 + (Y0 - R + 0.6 - 1.0) * t))
    v, m = [], 60
    for i in range(m + 1):
        t = i / m
        p, d = way(t), (way(t + 1e-3) - way(t - 1e-3)).normalized()
        s = Vector((-d.y, d.x)) * 0.75
        v += [(p.x + s.x, p.y + s.y, L.LAND + 0.02), (p.x - s.x, p.y - s.y, L.LAND + 0.02)]
    path = Y.mesh("path", v, [(2 * i, 2 * i + 1, 2 * i + 3, 2 * i + 2) for i in range(m)], PATH).name
    gate = []
    for s in (-1, 1):
        gate.append(S.box(f"gate-post{s}", (GATE + s * 0.36, L.WALL, 0.42), (0.11, 0.40, 0.84), WOOD, bevel=0.015).name)
    for i in range(5):                                      # the gate itself stands open, into the garden
        gate.append(S.box(f"gate-bar{i}", (GATE + 0.36, L.WALL - 0.28 - 0.115 * i, 0.36), (0.035, 0.05, 0.62), (0.62, 0.44, 0.29), bevel=0.006).name)
    for i, z in enumerate((0.20, 0.54)):
        gate.append(S.box(f"gate-rail{i}", (GATE + 0.36, L.WALL - 0.50, z), (0.045, 0.56, 0.05), (0.56, 0.39, 0.25), bevel=0.006).name)
    L.friends((X0, Y0, -4))
    assert path                                             # hill and path are for the painter
    every = rope + gate
    return {"every": [hill], "over": every, "bare": every, "least": {hill: 0.3}, "out": {"hills": 1, "ropes": 1, "ropeIsClosed": True, "piecesOfTheRope": n, "gateOpen": True, "friendsAt": "the lookout"}}


if __name__ == "__main__":
    L.run(NAME, build)
