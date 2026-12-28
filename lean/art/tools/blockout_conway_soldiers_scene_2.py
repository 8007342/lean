"""Block-out for scene-2 of `conway-soldiers`: an army of 28 pegs weighs less than the goal alone, shown as light in two equal tubes.

A tile at the distance d from the goal (0, 5) weighs g^d with g^2 + g = 1 (Soldiers/Weights.lean, army_lt_one). The army stands on the columns -3 to 3 and
the rows 0 to -3. The left tube holds the weight of the goal, 1, and the right one the sum over the army.

    blender-python lean/art/tools/blockout_conway_soldiers_scene_2.py OUT_DIR [--draft]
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

import blockout_conway_soldiers as W  # noqa: E402

NAME, U, X, Y0, Y1, CY = "conway-soldiers-scene-2", 0.190, 5, -4, 5, 0.00
G = (math.sqrt(5) - 1) / 2
DARK, FAR, GLOW = (0.20, 0.21, 0.33), (0.36, 0.38, 0.52), (1.0, 0.86, 0.42)
TUBE, TR = 0.62, 0.085                                      # the height that stands for the weight 1, and the radius


def weight(p):
    return G ** (abs(p[0] - W.GOAL[0]) + abs(p[1] - W.GOAL[1]))


def army():
    A = [(x, y) for x in range(-3, 4) for y in range(-3, 1)]
    total = sum(map(weight, A))
    assert abs(G * G + G - 1) < 1e-12 and len(A) == 28 and round(total, 4) == 0.7001 and weight(W.GOAL) == 1
    whole = sum(weight((x, y)) for x in range(-60, 61) for y in range(-60, 1))
    assert abs(whole - 1) < 1e-9 and total < whole, "all tiles behind the rope weigh as much as the goal"
    return A, total


def at(x, y, z=0.0):
    return Vector((x * U, CY + (y - 0.5) * U, z))


def build():
    A, total = army()
    C.start(False)
    Y.ground((0.42, 0.42, 0.54))
    Y.wall(1.95, (0.56, 0.54, 0.68), (0.32, 0.36, 0.50), h=1.6)
    a, b = at(-X - 0.5, Y0 - 0.5), at(X + 0.5, Y1 + 0.5)
    bed = [S.box("bed", (0, (a.y + b.y) / 2, 0.01), (b.x - a.x + 0.10, b.y - a.y + 0.10, 0.02), (0.30, 0.25, 0.28), bevel=0.005).name]
    tiles, pegs = [], []
    for x in range(-X, X + 1):
        for y in range(Y0, Y1 + 1):
            lit = (x, y) in A or (x, y) == W.GOAL
            t = weight((x, y)) ** 0.30 if lit else 0        # brighter means heavier; the exponent only makes the steps visible
            base = (0.52, 0.30, 0.14) if lit else FAR if y > 0 else DARK
            p = at(x, y)
            tiles.append(S.box(f"tile{x},{y}", (p.x, p.y, 0.025), (U - 0.012, U - 0.012, 0.05), tuple(round(m + (n - m) * t, 3) for m, n in zip(base, GLOW)), bevel=0.005).name)
            if (x, y) in A:
                pegs.append(Y.lathe(f"peg{x},{y}", at(x, y, 0.05), [(0.62 * r, 0.72 * h) for r, h in W.PEG], (0.94, 0.88, 0.78)).name)
    ry = at(0, 0.5).y
    rope = [S.cyl(f"rope-post{s}", (s * (b.x + 0.09), ry, 0.08), 0.03, 0.16, (0.48, 0.36, 0.28)).name for s in (-1, 1)]
    rope.append(S.capsule("rope", (-b.x - 0.09, ry, 0.10), (b.x + 0.09, ry, 0.10), 0.013, W.ROPE).name)
    tubes, light = [], {}
    for name, x, w in (("goal", -0.24, 1.0), ("army", 0.24, total)):
        y, z = 1.42, 0.07
        tubes.append(S.cyl(f"foot-{name}", (x, y, z / 2), TR + 0.045, z, (0.48, 0.36, 0.28)).name)
        light[name] = w * TUBE
        tubes.append(S.cyl(f"light-{name}", (x, y, z + w * TUBE / 2), TR, w * TUBE, GLOW).name)
        if w < 1:
            tubes.append(S.cyl(f"empty-{name}", (x, y, z + (1 + w) * TUBE / 2), TR, (1 - w) * TUBE, (0.26, 0.30, 0.44)).name)
        tubes.append(C.torus(f"rim-{name}", (x, y, z + TUBE), TR + 0.004, 0.012, (0.80, 0.88, 0.94)).name)
    assert light["goal"] == TUBE and abs(light["army"] / TUBE - total) < 1e-12 and len(pegs) == 28
    C.mac((-1.52, 0.86, 0), 0.54, facing=26, aim_r=(20, 14, 0), aim_l=(20, 14, 0), mood="curious")
    C.tla((1.46, 0.86, 0), 0.90, facing=-26)
    Y.tail_out(1)
    Y.dress((0.24, 0.42, 0.62))
    every = pegs + tubes + ["rope", "tile0,5"]
    over = pegs + tubes + rope + tiles + bed
    return {"every": every, "over": over, "bare": over, "gap": 40, "least": {n: 0.3 if n.startswith(("rim", "foot")) else 0.7 for n in every},
            "out": {"pegs": len(pegs), "weightOfTheArmy": round(total, 6), "weightOfTheGoal": 1, "goal": W.GOAL, "beyondTheRope": 0}}


if __name__ == "__main__":
    C.SKY = (0.40, 0.38, 0.56)
    hero.run(NAME, build, ((0.0, -3.0, 2.95), (0.0, 0.36, 0.14), 38, False), (-0.4, -0.5, 0.8), size=hero.SCENE)
