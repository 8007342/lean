"""Block-out for scene-1 of `conway-soldiers`: all tiles behind the rope weigh as much as the goal alone.

All light is equally bright, and a weight is an area. The goal on row 5 is lit as a whole: it weighs 1. A tile behind the rope, d steps from the goal, has a lit
square with the part g ** d of its area. Over all tiles without end these areas add up to exactly one tile. The rows 1 to 4 weigh something too, but they are
not part of the sum, and stay dark.

    blender-python lean/art/tools/blockout_conway_soldiers_scene_1.py OUT_DIR [--draft]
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

NAME, U, X, Y0, Y1, CX, CY = "conway-soldiers-scene-1", 0.300, 5, -4, 5, 0.0, 0.02
DARK, BED, LIGHT, ROPE = (0.27, 0.32, 0.42), (0.18, 0.19, 0.25), (1.0, 0.86, 0.46), (0.80, 0.66, 0.42)
G = (math.sqrt(5) - 1) / 2


def at(x, y, z=0.0):
    return Vector((CX + x * U, CY + y * U, z))


def build():
    d = lambda x, y: abs(x) + abs(y - 5)
    assert abs(G * G + G - 1) < 1e-12
    whole = sum(G ** d(x, y) for y in range(0, -120, -1) for x in range(-120, 121))
    assert abs(whole - 1) < 1e-9, "all tiles behind the rope weigh as much as the goal"
    C.start(False)
    S.box("ground", (0, 2, -0.05), (30, 20, 0.1), (0.36, 0.38, 0.44), bevel=0)
    S.box("wall", (0, 3.6, 0.5), (30, 0.2, 1.0), (0.42, 0.40, 0.50), bevel=0)
    a, b, k = at(-X - 0.5, Y0 - 0.5), at(X + 0.5, Y1 + 0.5), 0.05
    S.box("bed", ((a.x + b.x) / 2, (a.y + b.y) / 2, 0.01), (b.x - a.x + 2 * k, b.y - a.y + 2 * k, 0.02), BED, bevel=0.005)
    tiles, lit, seen = [], [], 0.0
    for x in range(-X, X + 1):
        for y in range(Y0, Y1 + 1):
            p, w = at(x, y), G ** d(x, y)
            S.box(f"tile{x},{y}", (p.x, p.y, 0.025), (U - 0.012, U - 0.012, 0.05), DARK, bevel=0.004)
            tiles.append(f"tile{x},{y}")
            if (x, y) == (0, 5) or y <= 0:
                s = (U - 0.012) * math.sqrt(w)
                S.box(f"light{x},{y}", (p.x, p.y, 0.0515), (s, s, 0.003), LIGHT, bevel=0)
                lit.append(f"light{x},{y}")
                seen += w if y <= 0 else 0
    r = at(0, 0.5).y
    for i, x in enumerate((a.x - 0.10, b.x + 0.10)):
        S.capsule(f"rope-post{i}", (x, r, 0), (x, r, 0.17), 0.032, (0.50, 0.36, 0.26))
    S.capsule("rope", (a.x - 0.10, r, 0.14), (b.x + 0.10, r, 0.14), 0.011, ROPE)
    C.tla((1.02, 1.98, 0), 1.06, facing=-24, tail=66)
    Y.dress((0.26, 0.38, 0.58))
    Y.look_down(-6)
    C.mac((-2.02, 0.55, 0), 0.58, facing=38, mood="curious")
    every = tiles + lit + ["rope"]
    return {"every": lit + ["rope"], "over": every, "bare": every, "least": {n: 0.3 for n in lit},
            "out": {"goal": [0, 5], "g": round(G, 6), "litTilesBehindTheRope": len(lit) - 1, "theirAreaInTiles": round(seen, 4), "areaOfAllWithoutEnd": 1, "sideOfTheLargest": round(G ** 2.5, 3)}}


if __name__ == "__main__":
    C.SKY = (0.45, 0.40, 0.56)
    hero.run(NAME, build, ((0.0, -4.3, 3.35), (0.0, 0.42, 0.18), 38), (-0.5, -0.3, 0.8), size=hero.SCENE)
