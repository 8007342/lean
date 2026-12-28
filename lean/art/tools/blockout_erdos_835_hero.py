"""Block-out for the new hero of `erdos-835`: five seed trays, each with a ribbon of its own colour, and a sixth without one.

A tray is a set of k = 4 of the 8 holes. Trays that differ in one seed need different ribbons. Asserted: the sixth tray differs from each of the five in
exactly one seed, and the five ribbons are all different. So none of the k + 1 = 5 colours is left for it. (The older layout is blockout_erdos_835.py.)

    blender-python lean/art/tools/blockout_erdos_835_hero.py OUT_DIR [--draft]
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

NAME, K, TOP, W, D, H = "erdos-835", 4, 0.56, 0.50, 0.28, 0.055
TRAY, SOIL, SEED, WOOD = (0.72, 0.52, 0.32), (0.26, 0.18, 0.13), (0.98, 0.92, 0.66), (0.60, 0.43, 0.29)
RIBBONS = ((0.56, 0.30, 0.76), (0.86, 0.22, 0.26), (0.97, 0.72, 0.16), (0.20, 0.56, 0.86), (0.96, 0.52, 0.68))
LAST = frozenset((0, 2, 5, 7))
FIVE = [LAST - {a} | {b} for a, b in ((0, 1), (2, 3), (5, 4), (7, 6), (0, 6))]
AT = [(-0.60, 0.33), (0.0, 0.33), (0.60, 0.33), (-0.30, -0.04), (0.30, -0.04)]


def tray(name, x, y, seeds, ribbon):
    S.box(name, (x, y, TOP + H / 2), (W, D, H), TRAY, bevel=0.010)
    got = [name]
    for i in range(2 * K):
        c, r = i % K, i // K
        p = (x + W * (c - 1.5) / 4.6 + 0.012, y + D * (0.5 - r) * 0.46, TOP + H)
        got.append(S.cyl(f"{name}-hole{i}", p, 0.040, 0.004, SOIL).name)
        if i in seeds:
            got.append(S.sphere(f"{name}-seed{i}", (p[0], p[1], p[2] + 0.012), (0.026, 0.020, 0.018), SEED).name)
    if ribbon:                                              # a band over the left end, with a bow in front
        bx = x - W / 2 + 0.040
        got.append(S.box(f"{name}-band", (bx, y, TOP + H / 2 + 0.002), (0.034, D + 0.010, H + 0.008), ribbon, bevel=0.003).name)
        for s in (-1, 1):
            got.append(S.sphere(f"{name}-bow{s}", (bx + 0.034 * s, y - D / 2 - 0.018, TOP + H / 2 + 0.006), (0.034, 0.014, 0.022), ribbon).name)
    return got


def build():
    assert len(LAST) == K and all(len(t) == K for t in FIVE) and len(set(FIVE)) == 5
    assert all(len(t & LAST) == K - 1 for t in FIVE), "the last tray differs from each of the five in one seed"
    assert len(set(RIBBONS)) == len(FIVE) == K + 1, "k + 1 colours, all of them used"
    C.start(False)
    S.box("floor", (0, 0, -0.05), (40, 30, 0.1), (0.78, 0.75, 0.66), bevel=0)
    S.box("glass", (0, 4.6, 2), (40, 0.05, 6), (0.86, 0.93, 0.90), bevel=0)
    for i in range(-4, 5):
        S.box(f"glass-post{i}", (1.5 * i + 0.3, 4.5, 2), (0.09, 0.09, 6), (0.98, 0.97, 0.93), bevel=0.006)
    S.box("table", (0.18, 0, TOP - 0.035), (2.75, 1.36, 0.07), WOOD, bevel=0.012)
    for x in (-1.05, 1.41):
        S.box(f"leg{x}", (x, -0.55, (TOP - 0.07) / 2), (0.10, 0.10, TOP - 0.07), (0.48, 0.34, 0.23), bevel=0.006)
    parts, trays = [], []
    for i, ((x, y), seeds) in enumerate(zip(AT, FIVE)):
        parts += tray(f"tray{i}", x, y, seeds, RIBBONS[i])
        trays.append(f"tray{i}")
    parts += tray("tray-last", 0.0, -0.44, LAST, None)
    trays.append("tray-last")
    C.mac((1.24, -0.22, TOP), 0.50, facing=-38, aim_r=(20, 14, 0), aim_l=(20, 14, 0), mood="puzzled")
    C.tla((-1.60, 0.42, 0), 0.98, facing=24)
    Y.tail_out(-1)
    Y.look_down(-4)
    every = trays + [n for n in parts if n.endswith("-band")]
    return {"gap": 40, "every": every, "over": parts, "bare": parts, "least": {n: 0.3 for n in trays},
            "out": {"k": K, "holesInATray": 2 * K, "seedsInEveryTray": K, "traysWithARibbon": 5, "traysWithout": 1, "trays": [sorted(t) for t in FIVE], "lastTray": sorted(LAST)}}


if __name__ == "__main__":
    C.SKY = (0.92, 0.95, 0.90)
    hero.run(NAME, build, ((-0.22, -3.45, 3.0), (-0.22, 0.06, 0.62), 36, False), (0.6, -0.4, 0.7))
