"""Block-out for scene-2 of `schur-fermat-mod-p`: a triangle of one colour among the points 0 to 18 gives a sum of three remainders of one kind.

The prime is 19, the exponent 3, the generator 2. The kind of d = 2^e is e modulo 3 (fermat_of_triangleRamsey). The pegs are at 0, 7 and 18, so the
distances are 7, 11 and 18, and all are cubes.

    blender-python lean/art/tools/blockout_schur_fermat_mod_p_scene_2.py OUT_DIR [--draft]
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

NAME, P, N, G, PEGS = "schur-fermat-mod-p-scene-2", 19, 3, 2, (0, 7, 18)
U, ROW, TOP = 0.158, -0.62, 0.20
BRASS, WOOD, BENCH, RED = (0.90, 0.70, 0.32), (0.42, 0.27, 0.17), (0.76, 0.58, 0.40), (0.84, 0.20, 0.17)


def check_numbers():
    kind, v = {}, 1
    for e in range(P - 1):
        kind[v] = e % N
        v = v * G % P
    assert len(kind) == P - 1, "2 is a generator modulo 19"
    i, j, l = PEGS
    d = [j - i, l - j, l - i]
    assert d == [7, 11, 18] and d[0] + d[1] == d[2] and {kind[x] for x in d} == {0}
    roots = [4, 5, 18]
    assert [pow(r, N, P) for r in roots] == d and (4 ** 3 + 5 ** 3 - 18 ** 3) % P == 0
    return d, roots


def build():
    d, roots = check_numbers()
    C.start(False)
    Y.ground((0.50, 0.38, 0.29))
    S.box("wall", (0, 2.6, 1.5), (14, 0.2, 3.0), (0.62, 0.50, 0.40), bevel=0)
    S.box("bench", (0, -0.36, TOP / 2), (3.40, 1.16, TOP), BENCH, bevel=0.02)
    x = lambda k: (k - (P - 1) / 2) * U
    base = [S.box("rail", (0, ROW, TOP + 0.02), (P * U + 0.02, 0.13, 0.04), WOOD, bevel=0.008).name]
    marks = [S.cyl(f"mark{k:02d}", (x(k), ROW, TOP + 0.043), 0.024, 0.008, BRASS, verts=24).name for k in range(P)]
    pegs = [Y.lathe(f"peg{k:02d}", (x(k), ROW, TOP + 0.04), [(0.0, 0.0), (0.030, 0.0), (0.028, 0.085), (0.044, 0.095), (0.044, 0.125), (0.0, 0.135)], (0.95, 0.90, 0.78), 24).name for k in PEGS]
    threads = []
    for n, (a, b, high) in enumerate(((0, 7, 0.22), (7, 18, 0.30), (0, 18, 0.62))):
        m, half = (x(a) + x(b)) / 2, (x(b) - x(a)) / 2
        pts = [Vector((m - half * math.cos(math.pi * t / 40), ROW + high * math.sin(math.pi * t / 40), TOP + 0.075 - 0.055 * math.sin(math.pi * t / 40) ** 0.5)) for t in range(41)]
        threads.append(C.tube(f"thread{n}", pts, 0.013, RED).name)
    C.mac((-1.36, 1.02, 0), 0.60, facing=22, aim_r=(20, 14, 0), aim_l=(20, 14, 0), mood="curious")
    C.tla((1.42, 0.98, 0), 0.92, facing=-24)
    Y.tail_out(1)
    Y.look_down(-6)
    free = [m for m in marks if int(m[4:]) not in PEGS]     # a peg stands on the other three
    every = free + pegs + threads
    return {"every": every, "over": every + base, "bare": every + base, "gap": 40, "least": {m: 0.5 for m in free},
            "out": {"prime": P, "exponent": N, "pegs": PEGS, "distances": d, "kind": 0, "roots": roots, "marks": len(marks)}}


if __name__ == "__main__":
    hero.run(NAME, build, ((0.0, -2.85, 3.45), (0.0, 0.28, 0.10), 38, False), (-0.35, -0.5, 0.85), size=hero.SCENE)
