"""Block-out for scene-2 of `np-complete-fast`: the questions in NP are exactly those that reduce to B.

The large bowl is B. The six small bowls inside the rope have one cord each, and it ends at B. The two bowls outside have none
(NPComplete.mem_NP_iff in PNP/ClosureHardness.lean).

    blender-python lean/art/tools/blockout_np_complete_fast_scene_2.py OUT_DIR [--draft]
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

NAME, B = "np-complete-fast-scene-2", (0.34, -0.32)
ROPE = (-0.20, -0.32, 1.06, 0.72)                           # the middle and the two half axes of the rope
SMALL, LARGE, TABLE, CORD, HEMP = (0.90, 0.62, 0.40), (0.24, 0.52, 0.56), (0.56, 0.38, 0.25), (0.86, 0.24, 0.20), (0.93, 0.84, 0.62)
R, BIG = 0.095, 0.185


def places():
    angles = [96 + i * (168 / 5) for i in range(6)]
    inside = [(B[0] + 1.18 * math.cos(math.radians(a)), B[1] + 0.52 * math.sin(math.radians(a))) for a in angles]
    outside = [(1.24, 0.02), (1.32, -0.58)]
    far = lambda p, r: math.hypot((p[0] - ROPE[0]) / (ROPE[2] - r), (p[1] - ROPE[1]) / (ROPE[3] - r))
    assert all(far(p, R + 0.02) < 1 for p in inside) and far(B, BIG + 0.1) < 1, "all six and B are inside; a cord between two points inside does not cross the rope"
    assert all(far(p, -R - 0.02) > 1 for p in outside), "two are outside"
    assert min(math.dist(p, q) for i, p in enumerate(inside + outside) for q in (inside + outside)[:i]) > 2.4 * R
    return inside, outside


def build():
    inside, outside = places()
    C.start(False)
    Y.ground((0.68, 0.56, 0.46))
    S.box("wall", (0, 2.6, 1.5), (14, 0.2, 3.0), (0.84, 0.84, 0.82), bevel=0)
    top = 0.12
    table = [S.cyl("table", (*B, top / 2), BIG + 0.09, top, TABLE, verts=64).name]
    large = Y.bowl("large", (*B, top), BIG, LARGE).name
    small = [Y.bowl(f"small{i}", (*p, 0.0), R, SMALL).name for i, p in enumerate(inside)]
    out = [Y.bowl(f"outside{i}", (*p, 0.0), R, SMALL).name for i, p in enumerate(outside)]
    cords = []
    for i, p in enumerate(inside):
        d = (Vector(B) - Vector(p)).normalized()
        a, b = Vector(p) + d * R * 0.96, Vector(B) - d * BIG * 0.98
        cords.append(S.capsule(f"cord{i}", (*a, 0.5 * R), (*b, top + 0.5 * BIG), 0.012, CORD).name)
    n = 120
    ring = [Vector((ROPE[0] + ROPE[2] * math.cos(2 * math.pi * i / n), ROPE[1] + ROPE[3] * math.sin(2 * math.pi * i / n), 0.016)) for i in range(n + 1)]
    rope = C.tube("rope", ring, 0.016, HEMP).name
    assert len(small) == len(cords) == 6 and len(out) == 2
    C.mac((-1.30, 1.12, 0), 0.60, facing=22, aim_r=(20, 14, 0), aim_l=(20, 14, 0), mood="curious")
    C.tla((1.40, 1.06, 0), 0.92, facing=-24)
    Y.tail_out(1)
    Y.look_down(-6)
    every = small + out + cords + [large, rope]
    return {"every": every, "over": every + table, "bare": every + table, "gap": 40, "least": {n: 0.7 for n in every},
            "out": {"inside": len(small), "outside": len(out), "cords": len(cords)}}

if __name__ == "__main__":
    hero.run(NAME, build, ((0.0, -2.75, 3.60), (0.0, 0.28, 0.05), 38, False), (-0.4, -0.4, 0.85), size=hero.SCENE)
