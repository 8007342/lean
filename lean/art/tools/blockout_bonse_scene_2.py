"""Block-out for scene-2 of `bonse`: a square of 17 by 17 flagstones in the corner of a strip that is 30 deep and 1001 long.

The first six primes in two parts: 2 * 3 * 5 = 30 and 7 * 11 * 13 = 1001, both larger than the next prime, 17. So the product of the six is larger than 17 * 17.
Bonse/Inequality.lean splits in this way from ten primes on; for fewer it computes both sides.

    blender-python lean/art/tools/blockout_bonse_scene_2.py OUT_DIR [--draft]
"""
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import blockout_classics as C  # noqa: E402
import courtyard as Y  # noqa: E402
import hero  # noqa: E402
import scene as S  # noqa: E402

import blockout_bonse as B  # noqa: E402

NAME, U, X0, Y0, DRAWN, TOP = "bonse-scene-2", 0.056, -1.42, -1.08, 90, 0.03


def check_numbers():
    six, following = B.PRIMES[:6], B.PRIMES[6]
    a, b = math.prod(six[:3]), math.prod(six[3:])
    assert six == [2, 3, 5, 7, 11, 13] and following == 17 and all(following % d for d in range(2, 17)) and not any(all(m % d for d in range(2, m)) for m in range(14, 17))
    assert (a, b) == (30, 1001) and min(a, b) > following and a * b == math.prod(six) == 30030 > following ** 2 == 289
    return a, b, following


def stones(name, cells, color, z):
    v, f, g = [], [], 0.0045
    for i, j in cells:
        x0, x1, y0, y1 = X0 + i * U + g, X0 + (i + 1) * U - g, Y0 + j * U + g, Y0 + (j + 1) * U - g
        f.append(tuple(range(len(v), len(v) + 4)))
        v += [(x0, y0, z), (x1, y0, z), (x1, y1, z), (x0, y1, z)]
    return Y.mesh(name, v, f, color).name


def build():
    deep, long, p = check_numbers()
    C.start(False)
    S.box("hilltop", (0, 2, -0.05), (30, 20, 0.1), (0.52, 0.66, 0.40), bevel=0)
    assert DRAWN < long
    bed = [S.box("bed", (X0 + DRAWN * U / 2, Y0 + deep * U / 2, TOP / 2 - 0.002), (DRAWN * U + 0.03, deep * U + 0.03, TOP), (0.18, 0.21, 0.27), bevel=0).name]
    square = [(i, j) for i in range(p) for j in range(p)]
    rest = [(i, j) for i in range(DRAWN) for j in range(deep) if i >= p or j >= p]
    assert len(square) == p * p == 289 and len(square) + len(rest) == DRAWN * deep
    dark, pale = [stones("dark", rest, (0.42, 0.47, 0.55), TOP + 0.002)], [stones("pale", square, B.PALE, TOP + 0.002)]
    C.mac((-1.12, 1.14, 0), 0.60, facing=14, aim_r=(20, 14, 0), aim_l=(20, 14, 0), mood="curious")
    C.tla((1.10, 1.08, 0), 0.90, facing=-22)
    Y.tail_out(1)
    Y.look_down(-6)
    every = dark + pale
    return {"every": every, "over": every + bed, "bare": every + bed, "gap": 40, "least": {n: 0.95 for n in every},
            "out": {"parts": [[2, 3, 5], [7, 11, 13]], "strip": [deep, long], "square": [p, p], "columnsDrawn": DRAWN}}


def after():
    right = min(hero.on_picture((X0 + DRAWN * U, Y0 + j * U, TOP))[0] for j in (0, 30))
    assert right > 1.0, "the strip leaves the picture on the right"
    return {"stripLeavesThePicture": True}


if __name__ == "__main__":
    C.SKY = (0.84, 0.90, 0.95)
    hero.run(NAME, build, ((0.0, -2.75, 3.60), (0.0, 0.28, 0.05), 38, False), (-0.4, -0.4, 0.85), after=after, size=hero.SCENE)
