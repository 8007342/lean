"""Block-out for scene-1 of `bricks`: a cube of 6 by 6 by 6 cells with 26 bricks of 1 by 2 by 4. Eight cells are left, as many as a brick has, and it does not fit.

In each of the six layers four flat bricks lie round a hole of 2 by 2. Two upright bricks stand in the shaft and fill its four lower layers. The hole that is left is
2 by 2 by 2. All cells are counted here, and every place for one more brick is tried. That no other way is better follows from the four colours of the page.

    blender-python lean/art/tools/blockout_bricks_scene_1.py OUT_DIR [--draft]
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


import itertools  # noqa: E402

NAME, N, U, CX, CY, Z = "bricks-scene-1", 6, 0.155, 0.16, 0.05, 0.04
TONE = {"x": (0.86, 0.47, 0.33), "y": (0.72, 0.29, 0.21), "z": (0.98, 0.86, 0.60)}
WOOD = (0.80, 0.66, 0.46)


def cells(p, s):
    return {tuple(a + b for a, b in zip(p, d)) for d in itertools.product(*map(range, s))}


def packing():
    B = []
    for k in range(N):
        ring = [((0, 0), (4, 2)), ((4, 0), (2, 4)), ((2, 4), (4, 2)), ((0, 2), (2, 4))]
        if k % 2:                                           # every second layer in the mirror, as in a good wall
            ring = [((N - x - a, y), (a, b)) for (x, y), (a, b) in ring]
        B += [((x, y, k), (a, b, 1)) for (x, y), (a, b) in ring]
    B += [((2, 2, 0), (2, 1, 4)), ((2, 3, 0), (2, 1, 4))]
    full = [c for b in B for c in cells(*b)]
    assert all(sorted(s) == [1, 2, 4] for _, s in B) and len(full) == len(set(full)) == 208, "no overlap"
    free = set(itertools.product(range(N), repeat=3)) - set(full)
    assert len(free) == 8 and free == cells((2, 2, 4), (2, 2, 2)), "eight cells are left, 2 by 2 by 2"
    places = [1 for s in set(itertools.permutations((1, 2, 4))) for p in itertools.product(range(N), repeat=3) if cells(p, s) <= free]
    assert not places, "one more brick does not fit"
    colour = [sum(sum(c) % 4 == k for c in itertools.product(range(N), repeat=3)) for k in range(4)]
    assert colour == [53, 55, 55, 53] and min(colour) // 2 == 26, "each brick takes two cells of each colour, so 26 is the most"
    return B


def at(p):
    return Vector((CX + (p[0] - N / 2) * U, CY + (p[1] - N / 2) * U, Z + p[2] * U))


def build():
    B = packing()
    C.start(False)
    Y.ground((0.68, 0.64, 0.64))
    wy = 2.6
    S.box("wall", (0, wy + 0.15, 1.5), (12, 0.3, 3.0), (0.80, 0.77, 0.78), bevel=0)
    for i in range(-1, 2):
        x, r = 1.75 * i, 0.66
        Y.front(f"arch{i}", [(x - r, 0.02), (x + r, 0.02)] + [(x + r * math.cos(math.pi * k / 24), 0.95 + r * math.sin(math.pi * k / 24)) for k in range(25)], wy - 0.02, wy + 0.02, (0.99, 0.94, 0.76))
    bricks, frame, w, g = [], [], N * U, 0.005
    for i, (p, s) in enumerate(B):
        m = at(p) + Vector(s) * U / 2
        axis = "xyz"[s.index(4)]
        S.box(f"brick{i}", m, tuple(U * a - 2 * g for a in s), TONE[axis], bevel=0.008)
        bricks.append(f"brick{i}")
    a, b, lining = at((2, 2, 4)), at((4, 4, 6)), []        # the walls and the floor of the hole are dark, so that one sees it
    m, e = (a + b) / 2, 0.004
    for i, (c, d) in enumerate((((m.x, m.y, a.z), (2 * U, 2 * U, e)), ((a.x, m.y, m.z), (e, 2 * U, 2 * U)), ((b.x, m.y, m.z), (e, 2 * U, 2 * U)), ((m.x, a.y, m.z), (2 * U, e, 2 * U)), ((m.x, b.y, m.z), (2 * U, e, 2 * U)))):
        lining.append(S.box(f"hole{i}", Vector(c) - Vector((0, 0, 0.012 if i else 0)), d, (0.26, 0.14, 0.12) if i else (0.36, 0.22, 0.17), bevel=0).name)
    t = 0.032                                               # the twelve edges of the open cube
    for a in range(3):
        for u, v in itertools.product((0, 1), repeat=2):
            c, d = [w / 2] * 3, [t] * 3
            o = [i for i in range(3) if i != a]
            c[o[0]], c[o[1]] = (-t / 2, w + t / 2)[u], (-t / 2, w + t / 2)[v]
            d[a] = w + 2 * t
            S.box(f"edge{a}{u}{v}", at((0, 0, 0)) + Vector(c), d, WOOD, bevel=0.004)
            frame.append(f"edge{a}{u}{v}")
    S.box("floor", (CX, CY, Z - t / 2), (w, w, t), WOOD, bevel=0)
    loose = Vector((1.08, -0.56, U / 2 + 0.004))            # the 27th brick lies beside the cube, 4 by 2 cells
    S.box("loose", loose, (4 * U, 2 * U, U), TONE["x"], bevel=0.008)
    marks = [S.box(f"mark{i}", loose + Vector(((i - 2) * U, 0, U / 2)), (0.007, 2 * U, 0.002), (0.55, 0.27, 0.18), bevel=0).name for i in (1, 2, 3)]
    marks.append(S.box("mark-long", loose + Vector((0, 0, U / 2)), (4 * U, 0.007, 0.002), (0.55, 0.27, 0.18), bevel=0).name)
    ruler, rx, ry = [], CX - w / 2 - t - 0.035, CY - w / 2 - t
    for i in range(N):                                      # six parts, each as long as a cell
        S.box(f"ruler{i}", (rx, ry, Z + (i + 0.5) * U), (0.06, 0.016, U - 0.006), (0.97, 0.83, 0.30) if i % 2 == 0 else (0.98, 0.96, 0.88), bevel=0.003)
        ruler.append(f"ruler{i}")
    C.tla((rx - 0.71, ry + 0.16, 0), 0.96, facing=20)
    Y.tail_out(-1, long=1.7, lift=(8, 0, 8), turn=128)       # towards the front: from above, the head hides what lies behind
    Y.dress((0.74, 0.31, 0.24))
    Y.look_down(-4)
    C.mac((1.47, 0.20, 0), 0.60, facing=-24, aim_r=(20, 14, 0), aim_l=(20, 14, 0), mood="puzzled")
    every = bricks + lining + frame + ["floor", "loose"] + marks + ruler
    top = [f"brick{i}" for i in range(20, 24)]
    return {"every": top + ["loose"] + ruler, "over": every, "bare": every, "gap": 40,
            "out": {"cube": [6, 6, 6], "bricksInTheCube": len(B), "looseBricks": 1, "brick": [1, 2, 4], "cellsLeft": 8, "hole": [2, 2, 2], "partsOfTheRuler": N}}


if __name__ == "__main__":
    C.SKY = (0.80, 0.77, 0.78)
    hero.run(NAME, build, ((-0.03, -2.75, 3.75), (-0.03, 0.06, 0.44), 42), (-0.5, -0.45, 0.8), size=hero.SCENE)
