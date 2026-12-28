"""Block-out for scene-1 of `mathlib-sperner`: a door stands on every side with a red and a teal stud. Three tiles have one, two and no doors.

    blender-python lean/art/tools/blockout_mathlib_sperner_scene_1.py OUT_DIR [--draft]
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
import blockout_sperner as P  # noqa: E402

NAME, SIDE = "mathlib-sperner-scene-1", 1.02
# the studs in front on the left, in front on the right, and behind
TILES = {"one": (-1.22, ("red", "teal", "yellow")), "two": (0.0, ("red", "red", "teal")), "none": (1.22, ("yellow", "yellow", "red"))}


def yard(ground=(0.87, 0.75, 0.55)):
    S.box("ground", (0, 1.0, -0.05), (30, 14, 0.1), ground, bevel=0)
    S.box("wall", (0, 2.9, 0.6), (30, 0.2, 1.2), (0.93, 0.84, 0.68), bevel=0)
    S.box("wall-foot", (0, 2.86, 0.09), (30, 0.2, 0.18), (0.80, 0.52, 0.36), bevel=0)


def door(name, a, b):
    """A small open door in the middle of the side from a to b: two posts, a lintel, and a leaf that is swung out."""
    d, m = (b - a).normalized(), (a + b) / 2
    turn, w, h, wood = math.degrees(math.atan2(d.y, d.x)), 0.24, 0.30, (0.58, 0.38, 0.22)
    for s in (-1, 1):
        S.box(f"{name}-post{s}", m + d * (s * w / 2) + Vector((0, 0, 0.05 + h / 2)), (0.032, 0.036, h), wood, rot=(0, 0, turn), bevel=0.004)
    S.box(f"{name}-top", m + Vector((0, 0, 0.05 + h)), (w + 0.06, 0.044, 0.034), wood, rot=(0, 0, turn), bevel=0.004)
    n = Vector((d.y, -d.x, 0))                              # outwards
    hinge = m - d * (w / 2 - 0.02)
    leaf = (0.35 * d + 0.94 * n).normalized()
    c = hinge + leaf * 0.10
    S.box(f"{name}-leaf", c + Vector((0, 0, 0.05 + h / 2 - 0.01)), (0.20, 0.016, h - 0.04), (0.80, 0.60, 0.38), rot=(0, 0, math.degrees(math.atan2(leaf.y, leaf.x))), bevel=0.003)
    return [f"{name}-post-1", f"{name}-post1", f"{name}-top", f"{name}-leaf"]


def build():
    C.start(False)
    yard()
    studs, doors, count, slabs = [], [], {}, []
    for t, (x, colours) in TILES.items():
        h = SIDE * math.sqrt(3) / 2
        p = [Vector((x - SIDE / 2, -0.62, 0)), Vector((x + SIDE / 2, -0.62, 0)), Vector((x, -0.62 + h, 0))]
        mid = sum(p, Vector()) / 3
        Y.prism(f"tile-{t}", [tuple((mid + (q - mid) * 1.10).xy) for q in p], 0.0, 0.05, (0.50, 0.45, 0.50))
        slabs.append(f"tile-{t}")
        for i, (q, c) in enumerate(zip(p, colours)):
            studs.append(S.sphere(f"stud-{t}{i}", q + Vector((0, 0, 0.052)), (0.075, 0.075, 0.048), P.COL[c]).name)
        n = 0
        for i in range(3):
            if {colours[i], colours[(i + 1) % 3]} == {"red", "teal"}:
                doors += door(f"door-{t}{i}", p[i], p[(i + 1) % 3])
                n += 1
        count[t] = n
        assert (n == 1) == (len(set(colours)) == 3) and n in (0, 1, 2), "one door exactly when all three colours are there"
    assert count == {"one": 1, "two": 2, "none": 0}, count
    C.tla((-0.62, 1.10, 0), 1.18, facing=8)
    Y.tail_out(-1)
    Y.look_down(-7)
    C.mac((0.66, 0.80, 0), 0.58, facing=-8, aim_r=(20, 14, 0), aim_l=(20, 14, 0), mood="curious")
    every = studs + doors
    return {"gap": 40, "every": every + slabs, "over": every + slabs, "bare": every + slabs, "least": {n: 0.15 for n in doors} | {n: 0.5 for n in slabs},
            "out": {"tiles": 3, "doors": count, "studs": {t: c for t, (_, c) in TILES.items()}}}


if __name__ == "__main__":
    C.SKY = (0.72, 0.86, 0.94)
    hero.run(NAME, build, ((0.0, -4.0, 2.75), (0.0, 0.12, 0.36), 38), (-0.2, -0.3, 0.95), size=hero.SCENE)
