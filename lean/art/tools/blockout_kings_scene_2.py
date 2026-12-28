"""Block-out for scene-2 of `kings`: a champion in the middle has beaten three others, who have beaten each other in a ring.

M beat A, B and C; A beat B, B beat C, C beat A. A pennant hangs near the loser and points to it, as in the main picture. The kings are worked out as in
Defs/Kings.lean: only M is one, so there is one wreath (king_iff_of_champion in Kings/Link.lean).

    blender-python lean/art/tools/blockout_kings_scene_2.py OUT_DIR [--draft]
"""
import itertools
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

import blockout_kings as K  # noqa: E402

NAME, H = "kings-scene-2", 0.50
BEAT = {"M": "ABC", "A": "B", "B": "C", "C": "A"}
POST = {"M": (-0.12, -0.10), "A": (0.22, 1.02), "B": (-1.12, -0.62), "C": (1.08, -0.70)}
LEAF, LEAF_D = (0.24, 0.52, 0.30), (0.16, 0.38, 0.22)


def kings(beat):
    return [k for k in beat if all(t in beat[k] or any(t in beat[m] for m in beat[k]) for t in beat if t != k)]


def league():
    games = [(w, l) for w in BEAT for l in BEAT[w]]
    assert len(games) == 6 and {frozenset(g) for g in games} == {frozenset(p) for p in itertools.combinations("ABCM", 2)}, "one ribbon between every two posts"
    assert set(BEAT["M"]) == set(BEAT) - {"M"}, "M is a champion"
    ring = {k: "".join(t for t in v if t != "M") for k, v in BEAT.items() if k != "M"}
    assert kings(BEAT) == ["M"] and kings(ring) == ["A", "B", "C"], "one king with the champion, three without it"
    return games


def build():
    games = league()
    C.start(False)
    Y.ground(K.LAWN)
    S.box("path", (0, 3.0, -0.09), (14, 1.0, 0.2), (0.86, 0.76, 0.60), bevel=0.01)
    Y.wall(3.5, (0.95, 0.89, 0.78), (0.76, 0.42, 0.30), h=1.0)
    posts, ribbons, pennants, wreath = [], [], [], []
    for k, (x, y) in POST.items():
        posts.append(Y.lathe(f"post{k}", (x, y, 0), [(0.0, 0.0), (0.062, 0.0), (0.055, 0.05), (0.052, H - 0.12), (0.066, H - 0.10), (0.066, H - 0.05), (0.04, H - 0.01), (0.0, H)], K.WOOD).name)
    z = 0.36
    for w, l in games:
        n = w + l
        u = (Vector(POST[l]) - Vector(POST[w])).normalized() * 0.05
        a, b = (POST[w][0] + u.x, POST[w][1] + u.y), (POST[l][0] - u.x, POST[l][1] - u.y)
        o, d, side = K.ribbon(f"ribbon{n}", a, b, z, z, K.BRICK, half=0.028, sag=0.03)
        ribbons.append(f"ribbon{n}")
        t1 = 1 - (0.12 if w == "M" else 0.36) / d.length      # the tip is near the loser; at two distances, so that no pennant covers another
        t0 = t1 - 0.25 / d.length
        p, q = (Vector((a[0] + t * d.x, a[1] + t * d.y, z + 0.035)) for t in (t0, t1))
        assert (q - Vector((*POST[l], z))).length < (p - Vector((*POST[w], z))).length, "the pennant hangs near the loser"
        s = side.normalized() * 0.078
        Y.mesh(f"pennant{n}", [p + s, p - s, q], [(0, 1, 2)], K.CHALK, 0.012)
        pennants.append(f"pennant{n}")
    for k in kings(BEAT):                                   # a wreath of leaves round the head of each king
        x, y = POST[k]
        wreath.append(C.torus(f"wreath{k}", (x, y, H - 0.03), 0.115, 0.022, LEAF_D).name)
        for i in range(16):
            a = 2 * math.pi * i / 16
            o = S.sphere(f"leaf{k}{i}", (x + 0.12 * math.cos(a), y + 0.12 * math.sin(a), H - 0.005), (0.046, 0.021, 0.013), LEAF if i % 2 else (0.36, 0.64, 0.34))
            o.rotation_euler = (0, 0, a + math.pi / 2 + (0.5 if i % 2 else -0.5))
            wreath.append(o.name)
    C.mac((-1.26, 1.02, 0), 0.60, facing=22, aim_r=(20, 14, 0), aim_l=(20, 14, 0), mood="curious")
    C.tla((1.34, 0.88, 0), 1.0, facing=-24)
    Y.tail_out(1)
    Y.dress(K.CHALK)
    body = bpy.data.objects["tla-body"]
    F.ring("sash", body, (0, -0.01, 0.42), 0.215, 0.032, K.BRICK)
    Y.look_down(-6)
    every = posts + ribbons + pennants
    over = every + wreath
    return {"every": every, "over": over, "bare": over, "gap": 40, "least": {"postA": 0.45, "ribbonMA": 0.45, **{n: 0.8 for n in pennants}}, "out": {"games": games, "kings": kings(BEAT), "wreaths": 1}}


if __name__ == "__main__":
    hero.run(NAME, build, ((0.0, -2.75, 3.60), (0.0, 0.28, 0.10), 38, False), (-0.4, -0.5, 0.85), size=hero.SCENE)
