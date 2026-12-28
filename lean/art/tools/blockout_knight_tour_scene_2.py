"""Block-out for scene-2 of `knight-tour`: the parts of a tour of 11 by 11, before they are joined.

As in `open_rows` of Knight/Large.lean: a tour of 5 by 5 that is not closed, a closed one of 5 by 6 at its right, and a closed one of 6 by 11 below. The
tours are read from the Lean file. That of 6 by 11 is made here from 6 by 5 and 6 by 6, by the exchange of two steps of Knight/Glue.lean.

    blender-python lean/art/tools/blockout_knight_tour_scene_2.py OUT_DIR [--draft]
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

NAME, U, GAP, X0, Y0, TOP, R = "knight-tour-scene-2", 0.170, 0.085, -1.50, 1.06, 0.05, 0.0092
CORDS = ((0.86, 0.30, 0.52), (0.46, 0.13, 0.66), (0.20, 0.36, 0.72))


def move(a, b):
    return sorted((abs(a[0] - b[0]), abs(a[1] - b[1]))) == [1, 2]


def check(T, m, n, closed):
    assert len(T) == len(set(T)) == m * n and all(0 <= r < m and 0 <= c < n for r, c in T), "every slab once"
    assert all(move(a, b) for a, b in zip(T, T[1:])) and move(T[-1], T[0]) == closed
    return T


def read(theorem, m, n, closed):
    src = open(os.path.join(HERE, "../../LeanBoard/Knight/Large.lean")).read().split(f"theorem {theorem} ")[1].split("decide")[0]
    T = [(int(a), int(b)) for a, b in re.findall(r"\((\d+), (\d+)\)", src)]
    if len(T) == m * n - 1:
        T = [(0, 0)] + T                                    # the corner stands in the definition, not in the list
    return check(T[:m * n], m, n, closed)


def glue(A, B, width):
    """The closed tour B, moved right by `width`, goes into the place of one step of the closed tour A."""
    B = [(r, c + width) for r, c in B]
    for i in range(len(A)):
        x, y = A[i], A[(i + 1) % len(A)]
        for M in (B, B[::-1]):
            if move(x, M[0]) and move(M[-1], y):
                return A[i + 1:] + A[:i + 1] + M
    raise AssertionError("no step to exchange")


def parts():
    five = read("open_five_five", 5, 5, False)
    six_five, six_six = read("closed_six_five", 6, 5, True), read("closed_six_six", 6, 6, True)
    return [(five, 5, 5, (0, 0), False), (check([(c, r) for r, c in six_five], 5, 6, True), 5, 6, (0, 5), True),
            (check(glue(six_five, six_six, 5), 6, 11, True), 6, 11, (5, 0), True)]


def build():
    P = parts()
    assert sum(m * n for _, m, n, _, _ in P) == 121 == 11 * 11 and [c for *_, c in P] == [False, True, True]
    C.start(False)
    S.box("snow", (0, 2, -0.05), (30, 20, 0.1), (0.90, 0.92, 0.96), bevel=0)
    S.box("wall", (0, 4.2, 0.5), (30, 0.2, 1.0), (0.66, 0.63, 0.74), bevel=0)
    rnd = random.Random(7)
    slabs, cords, ends = [], [], []
    for f, (T, m, n, (r0, c0), closed) in enumerate(P):
        at = lambda s, z: Vector((X0 + (c0 + s[1] + 0.5) * U + (GAP if c0 else 0), Y0 - (r0 + s[0] + 0.5) * U - (GAP if r0 else 0), z))
        for r in range(m):
            for c in range(n):
                slabs.append(S.box(f"slab{f}-{r}-{c}", at((r, c), TOP / 2), (U - 0.010, U - 0.010, TOP), K.SLATE, bevel=0.006).name)
        h = {s: TOP + R + rnd.choice((0.0, 0.009, 0.018, 0.027)) for s in T}
        steps = list(zip(T, T[1:])) + ([(T[-1], T[0])] if closed else [])
        for i, (a, b) in enumerate(steps):
            cords.append(S.capsule(f"cord{f}-{i}", at(a, h[a]), at(b, h[b]), R, CORDS[f]).name)
        if not closed:
            ends += [S.sphere(f"end{k}", at(s, h[s] + 0.012), (0.036,) * 3, CORDS[f]).name for k, s in enumerate((T[0], T[-1]))]
    assert len(ends) == 2 and len(cords) == 24 + 30 + 66
    C.tla((1.16, 0.40, 0), 0.94, facing=-20)
    Y.tail_out(1)
    Y.dress((0.44, 0.26, 0.50))
    Y.look_down(-6)
    # behind the fields, where the camera sees the front: from high above a painter gave the robot a tail on its back
    C.mac((-0.55, 1.52, 0), 0.50, facing=6, aim_r=(20, 14, 0), aim_l=(20, 14, 0), mood="proud")
    C.seamless("slab")
    every = slabs + cords + ends
    return {"every": ends + cords[::10], "over": every, "bare": every, "gap": 40, "least": {n: 0.3 for n in ends + cords},
            "out": {"fields": [[5, 5], [5, 6], [6, 11]], "closed": [False, True, True], "piecesOfTheCords": [24, 30, 66], "looseEnds": 2, "slabs": 121}}


if __name__ == "__main__":
    C.SKY = (0.84, 0.86, 0.94)
    hero.run(NAME, build, ((0.0, -2.55, 3.60), (0.0, 0.30, 0.05), 38, False), (-0.3, -0.3, 0.9), size=hero.SCENE)
