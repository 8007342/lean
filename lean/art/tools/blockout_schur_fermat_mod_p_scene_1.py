"""Block-out for scene-1 of `schur-fermat-mod-p`: six pegs, every two joined by a red or a blue thread, and one triangle of one colour.

The colours are found by a search through all 32768 ways: every one has a triangle of one colour (that is checked too), and this one has only two of them, the least
that is possible. One is red and is pulled tight, the other one is blue.

    blender-python lean/art/tools/blockout_schur_fermat_mod_p_scene_1.py OUT_DIR [--draft]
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


import itertools  # noqa: E402

import postroom as R  # noqa: E402

NAME, N, CX, CY, RAD = "schur-fermat-mod-p-scene-1", 6, -0.08, -0.08, 0.50
RED, BLUE, BRASS, IVORY = (0.86, 0.16, 0.14), (0.16, 0.36, 0.78), (0.86, 0.66, 0.28), (0.96, 0.93, 0.84)
TIGHT = (0, 2, 4)


def colouring():
    E = list(itertools.combinations(range(N), 2))
    at = {e: i for i, e in enumerate(E)}
    T = [(t, [at[e] for e in itertools.combinations(t, 2)]) for t in itertools.combinations(range(N), 3)]
    least, found = 99, []
    for m in range(1 << len(E)):
        one = [t for t, (i, j, k) in T if (m >> i & 1) == (m >> j & 1) == (m >> k & 1)]
        least = min(least, len(one))
        if len(one) == 2 and TIGHT in one and m >> at[(0, 2)] & 1 and bin(m).count("1") == 7:
            other = next(t for t in one if t != TIGHT)
            if not m >> at[other[:2]] & 1:
                found.append((m, other))
    assert least == 2, "with six points there is always a triangle of one colour"
    m, other = found[0]
    return {e: bool(m >> i & 1) for e, i in at.items()}, other


def build():
    red, other = colouring()
    C.start(False)
    R.room((0.60, 0.46, 0.36), (0.48, 0.36, 0.27))
    h = R.desk("bench", 0.0, 0.05, 3.3, 1.45, 0.60, (0.40, 0.27, 0.18))
    S.cyl("rim", (CX, CY, h + 0.025), RAD + 0.12, 0.05, BRASS, verts=96)
    S.cyl("face", (CX, CY, h + 0.032), RAD + 0.075, 0.05, IVORY, verts=96)
    z = h + 0.057
    P = [Vector((CX + RAD * math.sin(math.radians(60 * i)), CY + RAD * math.cos(math.radians(60 * i)), z)) for i in range(N)]
    pegs, threads, tight = [], [], []
    for i, p in enumerate(P):
        pegs.append(S.cyl(f"peg{i}", p + Vector((0, 0, 0.06)), 0.026, 0.12, (0.42, 0.26, 0.16), verts=32).name)
    for n, ((i, j), r) in enumerate(red.items()):
        mine = i in TIGHT and j in TIGHT
        assert not mine or r
        up = Vector((0, 0, 0.095 if mine else 0.030 + 0.003 * (n % 5)))
        name = S.capsule(f"thread{i}{j}", P[i] + up, P[j] + up, 0.0145 if mine else 0.0065, RED if r else BLUE).name
        (tight if mine else threads).append(name)
    q = P[2] + Vector((0, 0, 0.10))
    C.mac((q.x + 0.305, q.y + 0.09, h), 0.56, facing=-40, aim_l=(20, 14, 0), mood="happy")
    print("mac hand", Y.reach(-1, q + Vector((0.075, 0.01, 0.0)), "mac"))
    C.tla((-0.98, 1.02, 0), 1.08, facing=20, tail=-66)
    Y.dress((0.93, 0.88, 0.78))
    Y.look_down(-8)
    every = pegs + threads + tight
    return {"every": every, "over": every + ["rim", "face"], "bare": every, "held": [(-1, "mac")], "least": {n: 0.45 for n in pegs + threads},
            "out": {"pegs": N, "threads": len(red), "red": sum(red.values()), "blue": N * (N - 1) // 2 - sum(red.values()), "tight": TIGHT, "otherOfOneColour": other, "redThreads": [e for e in red if red[e]]}}


if __name__ == "__main__":
    hero.run(NAME, build, ((0.0, -2.25, 3.2), (0.0, 0.29, 0.66), 36), (-0.4, -0.45, 0.8), size=hero.SCENE)
