"""Block-out for scene-1 of `erdos-889-v0-gt-1`: a prime larger than the walk so far is always new.

The walk is 21, 22, 23. The stones 21 and 22 gave the seeds 3 and 7, 2 and 11; they are in the tray. On the stone 23 lies the seed 23, larger than each of them.
The area of a seed, seen from the front, is in proportion to its prime.

    blender-python lean/art/tools/blockout_erdos_889_v0_gt_1_scene_1.py OUT_DIR [--draft]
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

NAME, WALK = "erdos-889-v0-gt-1-scene-1", (21, 22, 23)
COLOURS = {2: (0.95, 0.80, 0.24), 3: (0.86, 0.34, 0.26), 7: (0.42, 0.66, 0.34), 11: (0.56, 0.36, 0.70), 23: (0.22, 0.46, 0.84)}


def primes(n):
    return [p for p in range(2, n + 1) if n % p == 0 and all(p % q for q in range(2, p))]


def radius(p):
    return 0.034 * math.sqrt(p)


def seed(name, p, x, y, z):
    r = radius(p)
    S.sphere(name, (x, y, z + r), (r, r * 0.85, r), COLOURS[p])
    return name


def build():
    met = sorted({p for n in WALK[:-1] for p in primes(n)})
    new = [p for p in primes(WALK[-1]) if p not in met]
    k = len(WALK) - 1
    assert met == [2, 3, 7, 11] and new == [23] and new[0] > k and new[0] > max(met)
    C.start(False)
    S.box("pond", (0, 0, -0.10), (30, 30, 0.1), (0.52, 0.70, 0.62), bevel=0)
    S.box("bank", (-2.55, 0.2, -0.02), (2.9, 12, 0.2), (0.62, 0.70, 0.46), bevel=0.03)
    S.box("wall", (0, 3.6, 0.3), (30, 0.2, 0.8), (0.88, 0.82, 0.70), bevel=0.01)
    S.box("glass", (0, 3.7, 2.4), (30, 0.05, 4), (0.82, 0.92, 0.90), bevel=0)
    for i in range(-3, 4):
        S.box(f"glass-post{i}", (1.3 * i + 0.3, 3.62, 2.2), (0.09, 0.08, 4), (0.95, 0.95, 0.91), bevel=0.006)
    xs, sy = (-0.55, 0.42, 1.42), 0.10
    for i, x in enumerate(xs):
        S.cyl(f"stone{i}", (x, sy, -0.01), 0.40, 0.14, (0.64, 0.65, 0.66), verts=64)
    big = seed("new-seed", new[0], xs[2] + 0.02, sy, 0.06)
    C.mac((xs[1], sy, 0.06), 0.62, facing=42, aim_r=(16, 14, 0), mood="curious")
    r = radius(new[0])
    print("mac hand", Y.reach(1, (xs[2] - 0.9 * r, sy - 0.08, 0.06 + 1.1 * r), "mac"))
    C.tla((-1.40, 0.30, 0.08), 1.16, facing=18, tail=-70)
    print("hands left", Y.reach(1, (-0.98, -0.12, 0.60)), Y.reach(-1, (-1.44, -0.16, 0.60)))
    c = Vector((-1.18, -0.20, 0.55))
    wood, names, widths = (0.60, 0.42, 0.27), [], [2 * radius(p) + 0.05 for p in met]
    tw = sum(widths) + 0.05
    S.box("tray", c, (tw, 0.26, 0.02), wood, bevel=0.004)
    S.box("tray-back", c + Vector((0, 0.125, 0.045)), (tw, 0.016, 0.09), wood, bevel=0.003)
    S.box("tray-front", c + Vector((0, -0.125, 0.02)), (tw, 0.016, 0.04), wood, bevel=0.003)
    x = c.x - tw / 2 + 0.025
    walls = [c.x - tw / 2 + 0.008, c.x + tw / 2 - 0.008]
    for j, (p, q) in enumerate(zip(met, widths)):           # one compartment for each kind that was met
        names.append(seed(f"seed{p}", p, x + q / 2, c.y - 0.01, c.z + 0.01))
        x += q
        if j < len(met) - 1:
            walls.append(x)
    for j, v in enumerate(walls):
        S.box(f"tray-wall{j}", (v, c.y, c.z + 0.035), (0.014, 0.26, 0.07), wood, bevel=0.002)
    every = names + [big]
    return {"held": [(-1, "tla"), (1, "tla")], "every": every, "over": every + ["tray", "tray-back", "tray-front"] + [f"tray-wall{j}" for j in range(len(walls))], "bare": every + ["tray", "tray-back", "tray-front"] + [f"tray-wall{j}" for j in range(len(walls))], "least": {n: 0.5 for n in every},
            "out": {"walk": WALK, "stepsBefore": k, "inTheTray": met, "onTheStone": new}}


if __name__ == "__main__":
    C.SKY = (0.84, 0.93, 0.92)
    hero.run(NAME, build, ((0.0, -4.2, 1.85), (0.0, 0.2, 0.56), 38), (-0.4, -0.3, 0.85), size=hero.SCENE)
