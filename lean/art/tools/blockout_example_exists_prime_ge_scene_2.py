"""Block-out for scene-2 of `example-exists-prime-ge`: a bundle of n! sticks and one more, and the measuring rods 2, 3, ..., n. Here n = 4.

24 sticks lie side by side, tied with two cords; one more of the same kind lies beside them, after a gap. A rod of the length k is exactly k sticks wide. The program checks that each rod goes
into the bundle without a rest, and leaves 1 of the 25.

    blender-python lean/art/tools/blockout_example_exists_prime_ge_scene_2.py OUT_DIR [--draft]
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

NAME, N, PITCH, TOP, LONG = "example-exists-prime-ge-scene-2", 4, 0.080, 0.62, 0.42
WOOD, WOOD2, CORD = (0.80, 0.60, 0.38), (0.74, 0.54, 0.33), (0.36, 0.52, 0.56)
ROD = {2: (0.78, 0.42, 0.34), 3: (0.40, 0.58, 0.44), 4: (0.44, 0.46, 0.68)}


def build():
    sticks = math.factorial(N)
    assert sticks == 24 and all(sticks % k == 0 and (sticks + 1) % k == 1 for k in range(2, N + 1))
    C.start(False)
    S.box("meadow", (0, 14, -0.1), (60, 30, 0.2), (0.24, 0.37, 0.34), bevel=0)
    S.box("evening", (0, 28, 1.5), (90, 0.1, 3.2), (0.86, 0.52, 0.32), bevel=0)
    S.box("bench", (0, 0, TOP - 0.04), (2.9, 0.95, 0.08), (0.46, 0.32, 0.22), bevel=0.012)
    for x in (-1.25, 1.25):
        S.box(f"bench-leg{x}", (x, 0, (TOP - 0.08) / 2), (0.12, 0.75, TOP - 0.08), (0.38, 0.26, 0.18), bevel=0.012)
    w = sticks * PITCH
    x0, y, r, names = -w / 2 - 0.24, 0.10, PITCH / 2 - 0.003, []
    gap = 0.11
    for i in range(sticks + 1):                             # the last one is the one that stays over
        x = x0 + PITCH * (i + 0.5) + gap * (i == sticks)
        S.capsule(f"stick{i}", (x, y - LONG / 2, TOP + r), (x, y + LONG / 2, TOP + r), r, WOOD if i % 2 else WOOD2)
        o = S.capsule(f"mark{i}", (x, y - 0.035, TOP + r), (x, y + 0.015, TOP + r), r + 0.0015, (0.55, 0.32, 0.22))
        names.append(f"stick{i}")
    for j, dy in enumerate((-0.12, 0.13)):                  # two cords, over and under
        S.box(f"cord{j}", (x0 + w / 2, y + dy, TOP + r), (w + 0.03, 0.022, 2 * r + 0.022), CORD, bevel=0.008)
    rods = []
    for k, x in ((2, -0.55), (3, -0.10)):                   # these two lie on the bench, in front
        assert k * PITCH < w
        S.box(f"rod{k}", (x, -0.33, TOP + 0.016), (k * PITCH, 0.055, 0.032), ROD[k], bevel=0.006)
        rods.append(f"rod{k}")
    e = x0 + w - 2 * PITCH                                  # the rod 4 lies exactly on the last four sticks
    S.box("rod4", (e, y - 0.165, TOP + 2 * r + 0.020), (4 * PITCH, 0.055, 0.032), ROD[4], bevel=0.006)
    rods.append("rod4")
    C.tla((0.45, 0.72, 0), 1.18, facing=0, tail=88)
    bpy.data.objects["tla-body"].rotation_euler.x += math.radians(14)
    Y.look_down(-4)
    print("hands left", Y.reach(1, (e + 0.05, y - 0.08, TOP + 0.16)), Y.reach(-1, (0.12, 0.30, TOP + 0.13)))
    C.mac((1.17, 0.12, TOP), 0.46, facing=-30, aim_r=(62, 14, 0), aim_l=(30, 20, 0), mood="proud")
    every = names + rods
    return {"held": [(-1, "tla"), (1, "tla")], "every": every, "over": every + [f"mark{i}" for i in range(sticks + 1)] + ["cord0", "cord1"], "bare": [f"stick{sticks}", f"mark{sticks}"],
            "least": {**{n: 0.2 for n in names}, f"stick{sticks}": 0.85, "rod4": 0.5}, "out": {"sticksInTheBundle": sticks, "oneMore": len(names) - sticks, "rods": [2, 3, 4], "eachRodLeaves": [(sticks + 1) % k for k in (2, 3, 4)]}}


if __name__ == "__main__":
    C.SKY = (0.18, 0.36, 0.44)
    hero.run(NAME, build, ((0.05, -3.0, 2.25), (0.05, 0.10, 0.80), 38), (-0.4, -0.5, 0.8), size=hero.SCENE)
