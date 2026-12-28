"""Block-out for scene-2 of `erdos-889-v0-gt-1`: a square of seeds without one corner, laid as a rectangle.

4 * 4 - 1 = 15 = (4 - 1) * (4 + 1). The three seeds of the short row become the new column; they are darker in both trays. In general
4^t - 1 = (2^t - 1)(2^t + 1), and no prime divides both factors (exists_two_primes_dvd_two_pow_even_sub_one).

    blender-python lean/art/tools/blockout_erdos_889_v0_gt_1_scene_2.py OUT_DIR [--draft]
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

NAME, U, MID, X = "erdos-889-v0-gt-1-scene-2", 0.212, -0.22, 0.70
SEED, SEED_D, WOOD, FLOOR = (0.93, 0.80, 0.52), (0.72, 0.38, 0.20), (0.56, 0.38, 0.24), (0.36, 0.42, 0.40)


def places():
    for t in range(2, 9):
        a, b = 2 ** t - 1, 2 ** t + 1
        assert a * b == 4 ** t - 1 and b - a == 2 and math.gcd(a, b) == 1
    left = {(r, c): r == 3 for r in range(4) for c in range(4) if (r, c) != (3, 3)}
    right = {(r, c): c == 4 for r in range(3) for c in range(5)}
    assert len(left) == len(right) == 15 and sum(left.values()) == sum(right.values()) == 3
    assert {p for p, new in left.items() if not new} == {p for p, new in right.items() if not new}, "the other twelve stay where they are"
    return left, right


def tray(name, x, rows, cols, seeds):
    w, h = cols * U, rows * U
    top = MID + 2 * U                                       # both trays begin at the same line behind
    y = top - h / 2
    base = [S.box(f"{name}-floor", (x, y, 0.012), (w + 0.02, h + 0.02, 0.024), FLOOR, bevel=0).name]
    for i in range(rows + 1):
        base.append(S.box(f"{name}-h{i}", (x, top - i * U, 0.03), (w + 0.03, 0.024 if i % rows else 0.045, 0.05 if i % rows else 0.07), WOOD, bevel=0.003).name)
    for j in range(cols + 1):
        base.append(S.box(f"{name}-v{j}", (x - w / 2 + j * U, y, 0.03), (0.024 if j % cols else 0.045, h + 0.03, 0.05 if j % cols else 0.07), WOOD, bevel=0.003).name)
    return base, [S.sphere(f"{name}-seed{r}{c}", (x - w / 2 + (c + 0.5) * U, top - (r + 0.5) * U, 0.052), (0.066, 0.050, 0.034), SEED_D if new else SEED).name for (r, c), new in seeds.items()]


def build():
    left, right = places()
    C.start(False)
    Y.ground((0.74, 0.74, 0.70))
    b1, one = tray("square", -X, 4, 4, left)
    b2, two = tray("rectangle", X, 3, 5, right)
    assert len(one) == len(two) == 15
    C.mac((-1.30, 1.12, 0), 0.60, facing=22, aim_r=(20, 14, 0), aim_l=(20, 14, 0), mood="curious")
    C.tla((1.40, 1.06, 0), 0.92, facing=-24)
    Y.tail_out(1)
    Y.look_down(-6)
    every = one + two
    return {"every": every, "over": every + b1 + b2, "bare": every + b1 + b2, "gap": 40, "least": {n: 0.85 for n in every},
            "out": {"seeds": [15, 15], "square": [4, 4], "rectangle": [3, 5], "moved": 3}}


if __name__ == "__main__":
    hero.run(NAME, build, ((0.0, -2.75, 3.60), (0.0, 0.28, 0.05), 38, False), (-0.4, -0.4, 0.85), size=hero.SCENE)
