"""Block-out for scene-2 of `np-union`: one machine with two checkers inside, and the first bit of the hint names the one that runs.

The hint is 1, 1, 0. As in branchVerifier (PNP/Union.lean) an empty hint is rejected, the bit 0 leads to the checker of A and the bit 1 to that of B. The
checker gets the question and the rest of the hint. A round token is the bit 1, a square one the bit 0.

    blender-python lean/art/tools/blockout_np_union_scene_2.py OUT_DIR [--draft]
"""
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import bpy  # noqa: E402,F401  (before mathutils)
import blockout_classics as C  # noqa: E402
import courtyard as Y  # noqa: E402
import hero  # noqa: E402
import scene as S  # noqa: E402

NAME, TOP, X, MID, W, D = "np-union-scene-2", 0.16, 0.66, -0.26, 0.86, 0.56
WOOD, FLOOR, DESK, GOLD, PEARL, BRASS = (0.48, 0.30, 0.19), (0.24, 0.34, 0.40), (0.78, 0.62, 0.44), (0.98, 0.76, 0.26), (0.97, 0.95, 0.90), (0.62, 0.44, 0.22)


def branch(hint):
    if not hint:
        return "rejected", []
    return ("B" if hint[0] else "A"), list(hint[1:])


def token(name, x, y, z, bit):
    if bit:
        return Y.lathe(name, (x, y, z), [(0.0, 0.0), (0.062, 0.0), (0.066, 0.010), (0.062, 0.026), (0.0, 0.026)], GOLD, 40).name
    return S.box(name, (x, y, z + 0.013), (0.112, 0.112, 0.026), GOLD, bevel=0.006).name


def build():
    hint = (1, 1, 0)
    who, rest = branch(hint)
    assert (who, rest) == ("B", [1, 0]) and branch(()) == ("rejected", []) and branch((0, 1)) == ("A", [1])
    side = {"A": -1, "B": 1}
    C.start(False)
    Y.ground((0.34, 0.26, 0.26))
    S.box("counter", (0, -0.44, TOP / 2), (3.30, 1.24, TOP), DESK, bevel=0.02)
    boxes, things = [], []
    for k, s in side.items():
        x = s * X
        boxes.append(S.box(f"box{k}-floor", (x, MID, TOP + 0.012), (W, D, 0.024), FLOOR, bevel=0).name)
        for t in (-1, 1):
            boxes.append(S.box(f"box{k}-x{t}", (x + t * W / 2, MID, TOP + 0.055), (0.045, D + 0.045, 0.11), WOOD, bevel=0.006).name)
            boxes.append(S.box(f"box{k}-y{t}", (x, MID + t * D / 2, TOP + 0.055), (W + 0.045, 0.045, 0.11), WOOD, bevel=0.006).name)
    x, z = side[who] * X, TOP + 0.024
    things += [S.sphere(f"question{i}", (x + (i - 1) * 0.20, MID + 0.12, z + 0.055), (0.055,) * 3, PEARL).name for i in range(3)]
    things += [token(f"rest{i}", x + (i - 1) * 0.20, MID - 0.10, z, b) for i, b in enumerate(rest)]
    py = -0.80                                              # the plate with the pointer and the first bit
    boxes.append(S.cyl("plate", (0, py, TOP + 0.012), 0.20, 0.024, BRASS, verts=64).name)
    goal = (x - W / 2 - 0.02, MID - D / 2 - 0.02)           # the near corner of the box
    a = math.atan2(goal[1] - py, goal[0])
    c, s = math.cos(a), math.sin(a)
    at = lambda u, v: (u * c - v * s, py + u * s + v * c)
    pointer = Y.prism("pointer", [at(*p) for p in ((0.02, -0.022), (0.13, -0.022), (0.13, -0.060), (0.215, 0), (0.13, 0.060), (0.13, 0.022), (0.02, 0.022))], TOP + 0.024, TOP + 0.050, PEARL, bevel=0).name
    first = token("first", *at(-0.085, 0), TOP + 0.024, hint[0])
    assert c > 0, "the pointer turns to the right"
    C.mac((-1.30, 1.12, 0), 0.60, facing=22, aim_r=(20, 14, 0), aim_l=(20, 14, 0), mood="curious")
    C.tla((1.40, 1.06, 0), 0.92, facing=-24)
    Y.tail_out(1)
    Y.look_down(-6)
    every = things + [pointer, first]
    return {"every": every, "over": every + boxes, "bare": every + boxes, "gap": 40, "least": {n: 0.8 for n in every},
            "out": {"hint": hint, "runs": who, "rest": rest, "inTheOtherBox": 0}}

if __name__ == "__main__":
    hero.run(NAME, build, ((0.0, -2.75, 3.60), (0.0, 0.28, 0.05), 38, False), (-0.4, -0.4, 0.85), size=hero.SCENE)
