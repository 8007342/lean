"""Block-out for scene-2 of `erdos-269-infinite`: two ribbons cut the tail of the sum into three zones.

P is the set of all primes, p = 7, p' = 11 and C = 2. The crates are 7, 8, 9, ... The first ribbon lies before 11 = p', and the second after 14 = C p.
The width of a crate is in proportion to log2 of its least common multiple. So a crate is wider only when a new factor comes in.

    blender-python lean/art/tools/blockout_erdos_269_infinite_scene_2.py OUT_DIR [--draft]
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
import figures as F  # noqa: E402
import hero  # noqa: E402
import scene as S  # noqa: E402

import packing_table as T  # noqa: E402

NAME, P1, P2, CP, LAST, GAP, TOP = "erdos-269-infinite-scene-2", 7, 11, 14, 24, 0.062, 0.42
PINE, INSIDE, RIBBON = (0.86, 0.70, 0.46), (0.50, 0.37, 0.25), (0.80, 0.24, 0.26)


def build():
    L = T.lcms(LAST)
    w = {n: 0.0125 * math.log2(L[n - 1]) for n in range(P1, LAST + 1)}
    assert all(w[n + 1] >= w[n] for n in range(P1, LAST))
    pos, x = {}, -1.78                                      # the same gap between all neighbours
    for n in w:
        pos[n] = x + w[n] / 2
        x += w[n] + GAP
    at = pos.get
    C.start(False)
    S.box("floor", (0, 0, -0.05), (40, 30, 0.1), (0.76, 0.73, 0.64), bevel=0)
    S.box("glass", (0, 3.2, 2), (40, 0.05, 6), (0.92, 0.95, 0.90), bevel=0)
    for i in range(-3, 4):
        S.box(f"glass-post{i}", (1.3 * i + 0.2, 3.12, 2), (0.08, 0.08, 6), (0.98, 0.97, 0.93), bevel=0.006)
    S.box("table", (8.0, 0, TOP - 0.035), (20.0, 1.10, 0.07), (0.70, 0.53, 0.36), bevel=0.01)      # it runs out of the picture on the right
    for i in range(4):
        S.box(f"leg{i}", (-1.85 + 1.3 * i, -0.45, (TOP - 0.07) / 2), (0.09, 0.09, TOP - 0.07), (0.54, 0.40, 0.27), bevel=0.006)
    crates, y = [], -0.24
    for n in range(P1, LAST + 1):
        s, x, t, h = w[n], at(n), 0.014, 0.12
        S.box(f"crate{n}", (x, y, TOP + 0.01), (s, s, 0.02), INSIDE, bevel=0)
        for k, (dx, dy, a, b) in enumerate(((0, -1, s, t), (0, 1, s, t), (-1, 0, t, s), (1, 0, t, s))):
            S.box(f"crate{n}-side{k}", (x + dx * (s - t) / 2, y + dy * (s - t) / 2, TOP + h / 2), (a, b, h), PINE, bevel=0.002)
        crates += [f"crate{n}"] + [f"crate{n}-side{k}" for k in range(4)]
    ribbons = []
    for i, n in enumerate((P2 - 0.5, CP + 0.5)):
        lo = int(n - 0.5)                                   # in the middle of the gap between two crates
        x = (at(lo) + w[lo] / 2 + at(lo + 1) - w[lo + 1] / 2) / 2
        S.box(f"ribbon{i}", (x, 0, TOP + 0.003), (0.036, 1.104, 0.006), RIBBON, bevel=0)
        S.box(f"ribbon{i}-end", (x, -0.553, TOP - 0.11), (0.036, 0.006, 0.23), RIBBON, bevel=0)
        assert at(lo) + w[lo] / 2 < x - 0.018 and x + 0.018 < at(lo + 1) - w[lo + 1] / 2, "the ribbon touches no crate"
        ribbons += [f"ribbon{i}", f"ribbon{i}-end"]
    mx = (at(P2) + at(CP)) / 2
    C.mac((mx, 0.22, TOP), 0.52, facing=-6, aim_r=(22, 14, 0), aim_l=(22, 14, 0), mood="proud")
    C.tla((-1.22, 1.02, 0), 1.24, facing=16, tail=-70)
    Y.apron((0.80, 0.62, 0.40), (0.70, 0.52, 0.32))
    Y.look_down(-6)
    every = crates + ribbons
    return {"every": [n for n in crates if n.startswith("crate") and int(n[5:].split("-")[0]) <= 15] + ribbons, "over": every, "bare": every, "least": {n: 0.0 for n in every} | {"ribbon0": 0.5, "ribbon1": 0.5},
            "out": {"p": P1, "nextPrime": P2, "Cp": CP, "cratesInTheZones": [P2 - P1, CP - P2 + 1, "without end"], "ribbons": 2, "lcm": {str(n): L[n - 1] for n in range(P1, 18)}}}


if __name__ == "__main__":
    C.SKY = (0.95, 0.96, 0.90)
    hero.run(NAME, build, ((0.0, -3.2, 2.75), (0.0, 0.22, 0.56), 36), (-0.4, -0.3, 0.85), size=hero.SCENE)
