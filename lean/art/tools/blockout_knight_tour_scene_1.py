"""Block-out for scene-1 of `knight-tour`: two fields of 6 by 5 slabs, each with its own closed cord. One piece of each cord is lifted at the border.

The two tours and the two pieces are read from lean/figures/knight-tour-glue.html, and tried again here. Row 0 is the far row.

    blender-python lean/art/tools/blockout_knight_tour_scene_1.py OUT_DIR [--draft]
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

import random  # noqa: E402
import re  # noqa: E402

import blockout_knight_tour as K  # noqa: E402

NAME, U, ROWS, COLS, SPACE, TOP, R = "knight-tour-scene-1", 0.275, 6, 5, 0.20, 0.06, 0.0125
LIFTED = (0.72, 0.36, 0.86)


def tours():
    """For each field: the closed tour, beginning at the end of its lifted piece."""
    page = open(os.path.join(HERE, "../../figures/knight-tour-glue.html")).read().split(">after<")[0]
    lines = [[(int(a), int(b)) for a, b in re.findall(r"[ML](\d+) (\d+)", re.sub(r"([ML]) ?", r"\1", d))] for d in re.findall(r'<path d="(M[^"HVhv]*)"', page)]
    got = []
    for x0 in (32, 182):
        sq = [[((y - 34) // 24, (x - x0) // 24) for x, y in p] for p in lines if all(x0 <= x <= x0 + 96 for x, _ in p)]
        lifted = min(sq, key=len)
        assert len(lifted) == 2
        steps = {frozenset(s) for p in sq for s in zip(p, p[1:])}
        assert len(steps) == 30 and all(sorted((abs(a[0] - b[0]), abs(a[1] - b[1]))) == [1, 2] for a, b in map(tuple, steps)), "thirty moves of a knight"
        walk, at = [lifted[1]], lifted[1]
        left = steps - {frozenset(lifted)}
        while left:
            s = next(s for s in left if at in s)
            left.remove(s)
            at = next(q for q in s if q != at)
            walk.append(at)
        assert walk[-1] == lifted[0] and len(set(walk)) == 30 == ROWS * COLS, "closed, and every slab once"
        got.append((walk, lifted))
    (a, b), (c, d) = got[0][1], got[1][1]
    k = lambda p, q: sorted((abs(p[0] - q[0]), abs(p[1] - q[1] - COLS)))
    assert (k(a, d) == [1, 2] and k(b, c) == [1, 2]) or (k(a, c) == [1, 2] and k(b, d) == [1, 2]), "over the border, the loose ends are joined by two moves"
    return got


def build():
    got = tours()
    C.start(False)
    S.box("snow", (0, 2, -0.05), (30, 20, 0.1), (0.90, 0.92, 0.96), bevel=0)
    S.box("wall", (0, 3.3, 0.5), (30, 0.2, 1.0), (0.66, 0.63, 0.74), bevel=0)
    S.box("wall-snow", (0, 3.26, 1.03), (30, 0.34, 0.10), (0.97, 0.98, 1.0), bevel=0.03)
    rnd = random.Random(4)
    slabs, cords, lifted = [], [], []
    width = COLS * U
    hook = Vector((0.0, 0.0, 0.0))
    for f, (walk, piece) in enumerate(got):
        x0 = -SPACE / 2 - width if f == 0 else SPACE / 2
        P = lambda s, z=TOP: Vector((x0 + (s[1] + 0.5) * U, 0.66 - (s[0] + 0.5) * U + 0.12, z))
        for r in range(ROWS):
            for c in range(COLS):
                q = P((r, c), TOP / 2)
                S.box(f"slab{f}-{r}{c}", q, (U - 0.014, U - 0.014, TOP), K.SLATE, bevel=0.010)
                slabs.append(f"slab{f}-{r}{c}")
        h = {s: TOP + R + rnd.choice((0.0, 0.012, 0.024, 0.036)) for s in walk}
        for i, (a, b) in enumerate(zip(walk, walk[1:])):
            S.capsule(f"cord{f}-{i}", P(a, h[a]), P(b, h[b]), R, K.CORD)
            cords.append(f"cord{f}-{i}")
        a, b = piece
        got[f] = (P(a, h[a]), P(b, h[b]))
        hook += (P(a, 0) + P(b, 0)) / 4
    hook.x, hook.z = 0.0, 0.50
    for f, (a, b) in enumerate(got):                        # the lifted piece goes up to the hook and down again
        p = hook + Vector(((-1, 1)[f] * 0.055, -0.017, 0))
        n = f"lifted{f}"
        S.capsule(n + "-a", a, p, R, LIFTED)
        S.capsule(n + "-b", p, b, R, LIFTED)
        lifted += [n + "-a", n + "-b"]
    C.mac((1.02, 1.42, 0), 0.62, facing=-12, aim_r=(20, 14, 0), aim_l=(20, 14, 0), mood="proud")
    pegs = []                                               # two pegs between the fields hold the lifted pieces
    for f in (0, 1):
        q = hook + Vector(((-1, 1)[f] * 0.055, 0, 0))
        pegs.append(S.capsule(f"holder{f}", (q.x, q.y, 0), q + Vector((0, 0, 0.03)), 0.017, (0.36, 0.38, 0.44)).name)
        pegs.append(S.sphere(f"holder-top{f}", q + Vector((0, 0, 0.045)), (0.030,) * 3, (0.36, 0.38, 0.44)).name)
    C.tla((-1.16, 1.40, 0), 1.05, facing=14, tail=-66)
    Y.dress((0.44, 0.26, 0.50))
    Y.look_down(-6)
    every = slabs + cords + lifted
    return {"every": cords + lifted, "over": every + pegs, "bare": every + pegs, "gap": 40, "least": {n: 0.3 for n in cords + lifted},
            "out": {"fields": 2, "slabsOfEach": 30, "piecesOfEachCord": 30, "liftedOfEach": 1, "pegs": 2}}


if __name__ == "__main__":
    C.SKY = (0.84, 0.86, 0.94)
    hero.run(NAME, build, ((0.0, -3.4, 3.4), (0.0, 0.34, 0.24), 38), (-0.3, -0.3, 0.9), size=hero.SCENE)
