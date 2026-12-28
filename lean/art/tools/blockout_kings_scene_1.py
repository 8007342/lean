"""Block-out for scene-1 of `kings`: three kings x, y and z. y has beaten x, and z has beaten y, so z is not x.

The league is that of the page and of the hero: x is A, y is D and z is B, as in lean/figures/kings-three.html. C stands behind and is no king. All six ribbons are
there. The two of the step are broad and red, and the other four are narrow and pale. A pennant points to the loser.

    blender-python lean/art/tools/blockout_kings_scene_1.py OUT_DIR [--draft]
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

import blockout_kings as K  # noqa: E402

NAME, KINGS = "kings-scene-1", "ADB"
POST = {"A": (-1.22, 0.02), "D": (-0.10, -0.92), "B": (1.18, 0.02), "C": (0.52, 1.10)}
PALE = (0.86, 0.66, 0.58)


def wreath(k, x, y, z=0.80):
    """A wreath of leaves round the post."""
    C.torus(f"wreath{k}", (x, y, z), 0.115, 0.024, (0.36, 0.48, 0.24))
    names = [f"wreath{k}"]
    for i in range(22):
        a = 2 * math.pi * i / 22
        o = S.sphere(f"wreath{k}-leaf{i}", (x + 0.13 * math.cos(a), y + 0.13 * math.sin(a), z + 0.018 * (-1) ** i), (0.052, 0.020, 0.012), C.GREEN if i % 2 else C.GREEN_D)
        o.rotation_euler = (0, math.radians(-24 * (-1) ** i), a + math.radians(52))
        names.append(o.name)
    return names


def build():
    games, king = K.check_numbers()
    x, y, z = KINGS
    assert set(KINGS) == set(king) and x in K.BEAT[y] and y in K.BEAT[z] and x != z, "the second beat the first, and the third beat the second"
    C.start(False)
    Y.ground(K.LAWN)
    Y.wall(3.1, (0.95, 0.89, 0.78), (0.76, 0.42, 0.30), h=1.0)
    posts, ribbons, pennants, wreaths = [], [], [], []
    for k, (px, py) in POST.items():
        Y.lathe(f"post{k}", (px, py, 0), [(0.0, 0.0), (0.075, 0.0), (0.065, 0.05), (0.06, 0.86), (0.075, 0.88), (0.075, 0.93), (0.045, 0.98), (0.0, 0.99)], K.WOOD)
        posts.append(f"post{k}")
        if k in KINGS:
            wreaths += wreath(k, px, py)
    for win, los in games:
        main = (win, los) in ((y, x), (z, y))
        h = 0.62 if main else {"AC": 0.52, "BC": 0.52, "AB": 0.36, "CD": 0.46}["".join(sorted(win + los))]
        a, b = POST[win], POST[los]
        u = (Vector(b) - Vector(a)).normalized() * 0.06
        a, b = (a[0] + u.x, a[1] + u.y), (b[0] - u.x, b[1] - u.y)
        o, d, side = K.ribbon(f"ribbon{win}{los}", a, b, h, h, K.BRICK if main else PALE, half=0.045 if main else 0.018)
        ribbons.append(f"ribbon{win}{los}")
        ln, half = (0.30, 0.095) if main else (0.17, 0.050)
        t0 = 0.66 if main else 0.70
        t1 = t0 + ln / d.length
        zz = h - 0.28 * t0 * (1 - t0) + 0.03
        p, q = Vector((a[0] + t0 * d.x, a[1] + t0 * d.y, zz)), Vector((a[0] + t1 * d.x, a[1] + t1 * d.y, zz + 0.01))
        s = side.normalized() * half
        Y.mesh(f"pennant{win}{los}", [p + s, p - s, q], [(0, 1, 2)], K.CHALK, 0.012)
        pennants.append(f"pennant{win}{los}")
    C.tla((2.42, 0.62, 0), 1.04, facing=-26, tail=66)
    Y.dress(K.CHALK)
    Y.look_down(-6)
    C.mac((1.95, -1.05, 0), 0.54, facing=-34, aim_r=(20, 14, 0), aim_l=(20, 14, 0), mood="proud")
    every = posts + ribbons + pennants
    return {"gap": 120, "every": every, "over": every + wreaths, "bare": every + wreaths, "least": {n: 0.3 if n.startswith("post") else 0.6 for n in every},
            "out": {"posts": 4, "ribbons": 6, "wreaths": 3, "kings": list(KINGS), "noKing": "C", "games": [f"{a} beat {b}" for a, b in games]}}


if __name__ == "__main__":
    C.SKY = (0.74, 0.87, 0.95)
    hero.run(NAME, build, ((0.72, -3.9, 3.5), (0.72, 0.10, 0.36), 37), (-0.4, -0.5, 0.85), size=hero.SCENE)
