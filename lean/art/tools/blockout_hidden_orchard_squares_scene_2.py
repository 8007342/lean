"""Block-out for scene-2 of `hidden-orchard-squares`: the Chinese remainder theorem finds a multiple of 10 with a multiple of 21 directly after it.

The trees 1 to 24 of one straight line of the orchard: tree number y stands at the height y. Blue: 10 divides y. Gold: 21 divides y. The place y = 20 is
that of the example on the page (exists_hidden_square).

    blender-python lean/art/tools/blockout_hidden_orchard_squares_scene_2.py OUT_DIR [--draft]
"""
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import bpy  # noqa: E402,F401  (before mathutils)
import blockout_classics as C  # noqa: E402
import courtyard as Y  # noqa: E402
import hero  # noqa: E402
import scene as S  # noqa: E402

NAME, N, STEP, ROW = "hidden-orchard-squares-scene-2", 24, 0.143, -0.20
BLUE, GOLD, BARK = (0.18, 0.42, 0.82), (0.98, 0.74, 0.20), (0.45, 0.34, 0.26)


def check_numbers():
    blue, gold = [y for y in range(1, N + 1) if y % 10 == 0], [y for y in range(1, N + 1) if y % 21 == 0]
    assert blue == [10, 20] and gold == [21] and math.gcd(10, 21) == 1
    place = [y for y in range(1, 1000) if y % 10 == 0 and (y + 1) % 21 == 0]
    assert place[0] == 20 and {b - a for a, b in zip(place, place[1:])} == {210}, "the first place, and then every 210"
    return blue, gold


def build():
    blue, gold = check_numbers()
    C.start(False)
    Y.ground((0.62, 0.66, 0.44))
    Y.wall(3.4, (0.92, 0.86, 0.74), (0.66, 0.50, 0.38), h=1.0)
    w = N * STEP
    base = [S.box("bed", (0, ROW, 0.006), (w + 0.06, 0.34, 0.012), (0.56, 0.44, 0.33), bevel=0.004).name]
    trunks, crowns, cords = [], [], []
    for y in range(1, N + 1):
        x = (y - (N + 1) / 2) * STEP
        trunks.append(S.capsule(f"tree{y}", (x, ROW, 0), (x, ROW, 0.46), 0.0125, BARK).name)
        for k, (dx, z) in enumerate(((-0.040, 0.50), (0.040, 0.53), (0.0, 0.58))):      # a few bare twigs with a bud
            crowns.append(S.capsule(f"twig{y}-{k}", (x, ROW, 0.40), (x + dx, ROW, z), 0.0065, BARK).name)
        if y in blue + gold:
            cords.append(S.cyl(f"cord{y}", (x, ROW, 0.20), 0.036, 0.13, BLUE if y in blue else GOLD).name)
    assert len(trunks) == 24 and len(cords) == 3
    C.mac((-1.30, 1.10, 0), 0.60, facing=22, aim_r=(20, 14, 0), aim_l=(20, 14, 0), mood="curious")
    C.tla((1.40, 1.04, 0), 0.92, facing=-24)
    Y.tail_out(1)
    Y.look_down(-6)
    every = trunks + cords
    return {"every": every, "over": every + crowns + base, "bare": every + crowns + base, "gap": 40, "least": {n: 0.4 for n in trunks},
            "out": {"trees": N, "blue": blue, "gold": gold, "place": 20, "again": 210}}


if __name__ == "__main__":
    hero.run(NAME, build, ((0.0, -3.1, 3.05), (0.0, 0.30, 0.10), 38, False), (-0.5, -0.4, 0.8), size=hero.SCENE)
