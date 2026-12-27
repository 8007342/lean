"""Block-out for the hero of `kings`: the league of four teams on the page, as four posts and six ribbons.

    blender-python lean/art/tools/blockout_kings.py OUT_DIR [--draft]
        # OUT_DIR/kings.png (1600x1000), -bare.png, -mask.png, -overlay.png (exact.py) and counts.json

A beat B and C, B beat C and D, C beat D, D beat A (lean/figures/kings-league.html, read and compared). The pennant of a ribbon points to the
loser, as the arrows on the page do. Kings are computed: A, B and D. Tlatoāni stands at D, which has won once: from D to A, and from A to B and C.
Mācron ties a ribbon at C, the post that is no king.
"""
import itertools
import json
import math
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import bpy  # noqa: E402
from mathutils import Vector  # noqa: E402
import blockout_classics as C  # noqa: E402
import courtyard as Y  # noqa: E402
import exact  # noqa: E402
import figures as F  # noqa: E402
import scene as S  # noqa: E402

NAME = "kings"
BEAT = {"A": "BC", "B": "CD", "C": "D", "D": "A"}
POST = {"A": (-1.12, 0.92), "D": (0.92, 0.92), "B": (-1.32, -0.72), "C": (1.12, -0.72)}
BRICK, CHALK, LAWN, WOOD = (0.72, 0.25, 0.18), (0.97, 0.96, 0.92), (0.50, 0.68, 0.36), (0.58, 0.41, 0.27)


def check_numbers():
    page = re.sub(r"<[^>]*>", " ", open(os.path.join(HERE, "../../figures/kings-league.html")).read())
    for t, l in BEAT.items():
        assert re.search(rf"{t} beat {' and '.join(l)}\b", page), "the league of the page"
    games = [(w, l) for w in BEAT for l in BEAT[w]]
    assert len(games) == 6 and {frozenset(g) for g in games} == {frozenset(p) for p in itertools.combinations("ABCD", 2)}, "one ribbon between every two posts"
    king = [k for k in BEAT if all(t in BEAT[k] or any(t in BEAT[m] for m in BEAT[k]) for t in BEAT if t != k)]
    assert king == ["A", "B", "D"] and len(king) != 2
    return games, king


def ribbon(name, a, b, z0, z1, color, half=0.036, sag=0.07, n=24):
    """A flat ribbon from a to b that hangs a little."""
    d = Vector((b[0] - a[0], b[1] - a[1], 0))
    side = Vector((-d.y, d.x, 0)).normalized() * half
    v = []
    for i in range(n + 1):
        t = i / n
        p = Vector((a[0] + t * d.x, a[1] + t * d.y, z0 + (z1 - z0) * t - 4 * sag * t * (1 - t) + 0.012 * math.sin(5 * math.pi * t)))
        v += [p + side, p - side]
    return Y.mesh(name, v, [(2 * i, 2 * i + 1, 2 * i + 3, 2 * i + 2) for i in range(n)], color, 0.008), d, side


def build():
    games, king = check_numbers()
    C.start(False)
    Y.ground(LAWN)
    S.box("path", (0, 2.72, -0.09), (14, 0.9, 0.2), (0.86, 0.76, 0.60), bevel=0.01)
    Y.wall(3.1, (0.95, 0.89, 0.78), (0.76, 0.42, 0.30), h=1.0)
    Y.plants([(-2.0, 2.0, 0.18, 11), (-0.35, 2.35, 0.15, 9), (2.35, 1.7, 0.18, 11)])
    posts, ribbons, pennants = [], [], []
    for k, (x, y) in POST.items():
        Y.lathe(f"post{k}", (x, y, 0), [(0.0, 0.0), (0.075, 0.0), (0.065, 0.05), (0.06, 0.80), (0.075, 0.82), (0.075, 0.87), (0.045, 0.92), (0.0, 0.93)], WOOD)
        posts.append(f"post{k}")
    level = {"AB": 0.70, "BC": 0.70, "CD": 0.70, "AD": 0.70, "AC": 0.58, "BD": 0.74}
    for w, l in games:
        z, n = level["".join(sorted(w + l))], w + l
        a, b = POST[w], POST[l]
        u = (Vector(b) - Vector(a)).normalized() * 0.06
        a, b = (a[0] + u.x, a[1] + u.y), (b[0] - u.x, b[1] - u.y)
        o, d, side = ribbon(f"ribbon{n}", a, b, z, z, BRICK)
        ribbons.append(f"ribbon{n}")
        t0, t1 = 0.76, 0.76 + 0.30 / d.length               # the pennant, near the loser and pointing to it
        zz = z - 4 * 0.07 * t0 * (1 - t0) + 0.03
        p, q = Vector((a[0] + t0 * d.x, a[1] + t0 * d.y, zz)), Vector((a[0] + t1 * d.x, a[1] + t1 * d.y, zz + 0.01))
        s = side.normalized() * 0.082
        Y.mesh(f"pennant{n}", [p + s, p - s, q], [(0, 1, 2)], CHALK, 0.012)
        pennants.append(f"pennant{n}")
    x, y = POST["D"]
    C.tla((x + 0.46, y + 0.30, 0), 1.08, facing=-34, tail=-62)
    Y.dress(CHALK)
    body = bpy.data.objects["tla-body"]
    F.ring("sash", body, (0, -0.01, 0.42), 0.215, 0.032, BRICK)
    F.rod("sash-end0", body, (0.10, -0.20, 0.42), (0.13, -0.235, 0.27), 0.028, 0.034, BRICK)
    F.rod("sash-end1", body, (0.07, -0.205, 0.42), (0.06, -0.245, 0.30), 0.026, 0.032, BRICK)
    Y.look_down(-10)
    print("hand left", Y.reach(-1, Vector((x + 0.06, y + 0.04, 0.84))))
    x, y = POST["C"]
    C.mac((x + 0.34, y + 0.02, 0), 0.52, facing=-32, aim_r=(118, 24, 0), aim_l=(20, 18, 0), mood="puzzled")
    h = Y.world("mac-hand_r")
    for s in (-1, 1):
        S.capsule(f"clip{s}", h, h + Vector((-0.10, 0.02 * s, 0.05 + 0.02 * s)), 0.011, (0.36, 0.40, 0.45))
    return games, king, posts, ribbons, pennants


if __name__ == "__main__":
    os.makedirs(C.OUT, exist_ok=True)
    games, king, posts, ribbons, pennants = build()
    bpy.context.scene.display.light_direction = Vector((-0.4, -0.5, 0.85)).normalized()
    C.shot(NAME, (0.15, -3.5, 4.3), (0.15, 0.50, 0.28), 43)
    if "--draft" in sys.argv:
        sys.exit(0)
    every = posts + ribbons + pennants
    got = exact.layers(C.OUT, NAME, every, every, every)
    out = {"size_px": [S.W, S.H], "posts": POST, "games": [{"winner": w, "loser": l, "pennant_px": got[f"pennant{w}{l}"]["centre_px"]} for w, l in games], "kings": king, "tlatoaniAt": "D", "macronAt": "C",
           "post_px": {p[-1]: got[p]["centre_px"] for p in posts}, "seen": {n: got[n]["part_seen"] for n in every}}
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump(out, f, indent=1)
    print(out["seen"])
    assert all(got[p]["part_seen"] > 0.85 for p in pennants) and all(got[p]["part_seen"] > 0.7 for p in ribbons) and all(got[p]["part_seen"] > 0.4 for p in posts)
    print("ok:blockout", NAME)
