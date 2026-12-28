"""Block-out for scene-1 of `example-exists-prime-ge`: Tlatoāni sets the white pebble on a stone that does not glow.

The stones are 1, 2, 3, ... from the left, and the primes glow: this is computed. The pebble lies on 8; the next glowing stone is 11.

    blender-python lean/art/tools/blockout_example_exists_prime_ge_scene_1.py OUT_DIR [--draft]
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

NAME, LAST, PICK = "example-exists-prime-ge-scene-1", 60, 8
GREY, GLOW, HALO = (0.50, 0.48, 0.47), (1.0, 0.86, 0.46), (0.42, 0.47, 0.36)


def prime(n):
    return n > 1 and all(n % d for d in range(2, n))


def at(k, z=0.0):
    """The path comes from the left, bends away from us and runs to the horizon."""
    t = k - 1
    return Vector((-2.05 + 0.44 * t - 0.0013 * t * t, -0.35 + 0.034 * t * t * (0.35 + 0.65 * min(1, t / 14)), z))


def build():
    nxt = next(k for k in range(PICK, LAST) if prime(k))
    assert not prime(PICK) and nxt == 11
    C.start(False)
    S.box("meadow", (0, 30, -0.1), (120, 70, 0.2), (0.20, 0.33, 0.31), bevel=0)
    S.box("evening", (0, 64, 1.2), (160, 0.1, 2.6), (0.86, 0.52, 0.32), bevel=0)
    every, glowing = [], []
    for k in range(1, LAST + 1):
        p = at(k)
        r = 0.185
        o = S.cyl(f"stone{k}", (p.x, p.y, 0.035), r, 0.07, GLOW if prime(k) else GREY, verts=40)
        o.scale = (1.0, 0.86, 1)
        if prime(k):
            h = S.cyl(f"halo{k}", (p.x, p.y, 0.004), r * 1.45, 0.008, HALO, verts=40)
            h.scale = (1.0, 0.86, 1)
            glowing.append(k)
        if k <= 13:
            every.append(f"stone{k}")
    import random
    rnd = random.Random(8)
    for i in range(46):                                     # tufts of grass beside the path
        x, y = rnd.uniform(-3.2, 4.2), rnd.uniform(-0.95, 4.5)
        if min((at(k) - Vector((x, y, 0))).length for k in range(1, 20)) > 0.38:
            for j in range(3):
                C.tube(f"tuft{i}{j}", [(x, y, 0), (x + 0.03 * (j - 1), y, 0.07), (x + 0.07 * (j - 1), y, 0.12)], 0.010, (0.27, 0.43, 0.36), [1, 0.8, 0.2])
    p = at(PICK)
    S.sphere("pebble", (p.x, p.y - 0.01, 0.105), (0.058, 0.052, 0.040), (0.98, 0.97, 0.94))
    C.tla((p.x + 0.02, p.y + 0.50, 0), 1.0, facing=0, tail=78)
    bpy.data.objects["tla-body"].rotation_euler.x += math.radians(40)
    Y.look_down(-26)
    F.rbox("satchel", bpy.data.objects["tla-body"], (0.25, 0.0, 0.36), (0.05, 0.10, 0.085), 0.02, (0.62, 0.50, 0.34))
    print("hand left", Y.reach(-1, (p.x - 0.03, p.y + 0.06, 0.18)))
    q = at(PICK - 2)
    C.mac((q.x, q.y + 0.50, 0), 0.46, facing=52, aim_r=(82, 8, 0), aim_l=(24, 18, 0))
    hand = Y.world("mac-hand_r")
    S.sphere("lamp", hand + Vector((0.03, -0.01, 0)), (0.030,) * 3, (0.45, 0.95, 0.92))
    every.append("pebble")
    return {"held": [(-1, "tla")], "every": every, "over": every + [f"halo{k}" for k in glowing if k <= 13], "bare": ["pebble"],
            "least": {**{f"stone{k}": 0.5 for k in range(1, 14)}, "stone8": 0.4, "pebble": 0.5},
            "out": {"pebbles": 1, "pebbleOnStone": PICK, "glows": False, "nextGlowing": nxt, "glowingUpTo13": [k for k in glowing if k <= 13]}}


if __name__ == "__main__":
    C.SKY = (0.18, 0.36, 0.44)
    hero.run(NAME, build, ((0.10, -4.5, 1.95), (0.10, 0.55, 0.72), 34), (-0.4, -0.5, 0.8), size=hero.SCENE)
