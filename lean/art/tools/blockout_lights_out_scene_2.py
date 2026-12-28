"""Block-out for scene-2 of `lights-out`: the eight niches of a quiet set, and a cord between any two of them that are neighbours.

The set is the first one of `patterns4` in Defs/LightsOut.lean. The program works out the cords. Each niche of the set has an odd number of them, and each
cord has two ends. So the number of niches is even.

    blender-python lean/art/tools/blockout_lights_out_scene_2.py OUT_DIR [--draft]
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

import re  # noqa: E402

import blockout_lights_out as L  # noqa: E402

NAME, N, U, V, CX, CZ, WY = "lights-out-scene-2", 4, 0.47, 0.545, -0.36, 1.56, 1.0      # the rows are farther apart than the columns, so that one sees the upright cords
RIM, CORD = (0.30, 0.78, 0.74), (0.98, 0.72, 0.36)


def the_set():
    src = open(os.path.join(HERE, "../../LeanBoard/Defs/LightsOut.lean")).read().split("def patterns4")[1].split("def patterns5")[0]
    rows = re.findall(r"\[([01](?:, [01]){3})\]", src)[:4]
    Q = {(r, c) for r, row in enumerate(rows) for c, v in enumerate(row.split(", ")) if v == "1"}
    near = lambda p: [(p[0] + a, p[1] + b) for a, b in ((1, 0), (-1, 0), (0, 1), (0, -1)) if 0 <= p[0] + a < N and 0 <= p[1] + b < N]
    assert all(sum(q in Q for q in [(r, c)] + near((r, c))) % 2 == 0 for r in range(N) for c in range(N)), "a quiet set: pressing all of it changes nothing"
    pairs = sorted((p, q) for p in Q for q in near(p) if q in Q and p < q)
    ends = {p: sum(p in e for e in pairs) for p in Q}
    assert sorted(Q) == [(0, 1), (0, 2), (0, 3), (1, 0), (1, 2), (2, 0), (2, 1), (3, 0)] and len(pairs) == 6
    assert sorted(ends.values()) == [1] * 6 + [3] * 2 and sum(ends.values()) == 2 * len(pairs), "odd numbers with an even sum"
    return Q, pairs, ends


def at(p):
    return CX + (p[1] - 1.5) * U, CZ + (1.5 - p[0]) * V


def build():
    Q, pairs, ends = the_set()
    C.start(False)
    S.box("ground", (0, 0, -0.05), (12, 8, 0.1), (0.33, 0.33, 0.44), bevel=0)
    S.box("wall", (0, WY + 0.1, 2.0), (12, 0.2, 4.0), L.PLASTER, bevel=0)
    S.box("wall-foot", (0, WY - 0.01, 0.1), (12, 0.06, 0.2), (0.30, 0.27, 0.38), bevel=0.01)
    niches, lamps, rims, cords = [], [], [], []
    for r in range(N):
        for c in range(N):
            x, z = at((r, c))
            niches.append(Y.front(f"edge{r}{c}", L.arch(x, z, 0.262, 0.302), WY - 0.012, WY + 0.05, L.WARM).name)
            niches.append(Y.front(f"niche{r}{c}", L.arch(x, z, 0.222, 0.262), WY - 0.018, WY + 0.05, L.GLOW).name)
            lamps.append(S.sphere(f"lamp{r}{c}", (x, WY - 0.05, z - 0.02), (0.068, 0.05, 0.074), L.ON).name)
            if (r, c) in Q:
                rims.append(Y.front(f"rim{r}{c}", L.arch(x, z, 0.326, 0.366), WY - 0.008, WY + 0.05, RIM).name)
    for i, (p, q) in enumerate(pairs):                      # from rim to rim, with a knob at both ends
        a, b = (Vector((at(s)[0], WY - 0.05, at(s)[1])) for s in (p, q))
        d = (b - a).normalized()
        half = 0.163 if abs(d.x) > 0.5 else 0.183
        a, b = a + d * half, b - d * half
        cords.append(S.capsule(f"cord{i}", a, b, 0.017, CORD).name)
        cords += [S.sphere(f"knob{i}{k}", e, (0.027,) * 3, CORD).name for k, e in enumerate((a, b))]
    C.mac((-1.72, 0.42, 0.0), 0.52, facing=26, aim_r=(20, 16, 0), aim_l=(20, 16, 0), mood="curious")
    C.tla((1.36, 0.42, 0), 1.22, facing=-24)
    Y.tail_out(1)
    Y.dress((0.80, 0.78, 0.82))
    Y.look_down(-10)
    every = rims + cords + lamps
    return {"every": every, "over": every + niches, "bare": every + niches, "gap": 40, "least": {n: 0.15 for n in rims},
            "out": {"niches": N * N, "set": sorted(Q), "cords": len(pairs), "cordsAtEachNiche": {f"{r},{c}": k for (r, c), k in sorted(ends.items())}, "ends": sum(ends.values())}}


if __name__ == "__main__":
    hero.run(NAME, build, ((0.0, -5.2, 1.62), (0.0, 1.0, 1.20), 45, False), (-0.3, -0.6, 0.7), size=hero.SCENE)
