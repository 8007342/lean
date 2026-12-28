"""Block-out for scene-2 of `loomis-whitney`: the inequality of Cauchy and Schwarz, squared, for two functions with two steps.

The functions have the values 1, 2 and 2, 1 on two pieces of length 1. The square of the mixed integral is 16, the product of the integrals of the squares
is 25 (sq_lintegral_mul_le in Proofs/LoomisWhitney.lean).

    blender-python lean/art/tools/blockout_loomis_whitney_scene_2.py OUT_DIR [--draft]
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import bpy  # noqa: E402,F401  (before mathutils)
import blockout_classics as C  # noqa: E402
import courtyard as Y  # noqa: E402
import hero  # noqa: E402
import scene as S  # noqa: E402

NAME, U, TOP, MID, A, B = "loomis-whitney-scene-2", 0.182, 0.16, -0.44, (1, 2), (2, 1)
ORANGE, TEAL, PLUM, WOOD, FLOOR = (0.95, 0.56, 0.20), (0.16, 0.56, 0.54), (0.58, 0.36, 0.58), (0.50, 0.34, 0.22), (0.86, 0.80, 0.70)


def check_numbers():
    mixed = sum(a * b for a, b in zip(A, B))
    aa, bb = sum(a * a for a in A), sum(b * b for b in B)
    assert (mixed ** 2, aa * bb) == (16, 25) and mixed == 4 and aa == bb == 5
    assert aa * bb - mixed ** 2 == (A[0] * B[1] - A[1] * B[0]) ** 2 == 9
    return mixed, aa


def build():
    inner, side = check_numbers()
    C.start(False)
    Y.ground((0.60, 0.55, 0.58))
    S.box("table", (0, MID, TOP / 2), (3.30, 1.24, TOP), (0.80, 0.66, 0.50), bevel=0.02)
    w = side * U
    base = [S.box("tray", (0, MID, TOP + 0.012), (w + 0.02, w + 0.02, 0.024), FLOOR, bevel=0).name]
    for i in range(side + 1):
        edge = i % side == 0
        t, z = (0.045, 0.07) if edge else (0.010, 0.028)
        base.append(S.box(f"tray-h{i}", (0, MID - w / 2 + i * U, TOP + z / 2), (w + 0.045, t, z), WOOD, bevel=0).name)
        base.append(S.box(f"tray-v{i}", (-w / 2 + i * U, MID, TOP + z / 2), (t, w + 0.045, z), WOOD, bevel=0).name)
    s = U - 0.026
    cubes = [S.box(f"cube{r}{c}", (-w / 2 + (c + 0.5) * U, MID + w / 2 - (r + 0.5) * U, TOP + 0.024 + s / 4), (s, s, s / 2), ORANGE, bevel=0.008).name for r in range(inner) for c in range(inner)]
    assert len(cubes) == 16 and side * side - len(cubes) == 9
    stairs = []
    for name, x, f, color in (("a", -1.02, A, TEAL), ("b", 1.02, B, PLUM)):        # each function as two piles of blocks
        for i, high in enumerate(f):
            for k in range(high):
                stairs.append(S.box(f"stair-{name}{i}{k}", (x + (i - 0.5) * U, MID, TOP + (k + 0.5) * U), (U - 0.006,) * 3, color, bevel=0.010).name)
    assert len(stairs) == 6
    C.mac((-1.30, 1.12, 0), 0.60, facing=22, aim_r=(20, 14, 0), aim_l=(20, 14, 0), mood="curious")
    C.tla((1.40, 1.06, 0), 0.92, facing=-24)
    Y.tail_out(1)
    Y.look_down(-6)
    every = cubes + stairs
    return {"every": every, "over": every + base, "bare": every + base, "gap": 40, "least": {n: 0.35 for n in stairs},
            "out": {"values": [A, B], "mixed": inner, "squares": [side, side], "filled": 16, "places": 25}}

if __name__ == "__main__":
    hero.run(NAME, build, ((0.0, -2.75, 3.60), (0.0, 0.28, 0.05), 38, False), (-0.4, -0.4, 0.85), size=hero.SCENE)
