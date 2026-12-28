"""Block-out for the hero of `mertens-first`: an uneven stone stair and a smooth red rail over it, both to one scale.

At each prime p up to 31 the stair climbs by (log p) / p, and the rail is log x. So the gap between them is the bounded error of the theorem.

    blender-python lean/art/tools/blockout_mertens_first.py OUT_DIR [--draft]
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

NAME, X0, KX, KZ, Y0, END = "mertens-first", -0.98, 0.098, 0.60, 0.25, 34
STONE, STONE_D, RED, RED_D = (0.76, 0.75, 0.71), (0.66, 0.65, 0.62), (0.82, 0.22, 0.18), (0.62, 0.18, 0.16)


def build():
    primes = [p for p in range(2, END) if all(p % d for d in range(2, p))]
    at = lambda x: X0 + KX * x
    C.start(False)
    S.box("lawn", (0, 8, -0.1), (50, 30, 0.2), (0.58, 0.74, 0.44), bevel=0)
    for k, (x, y, r) in enumerate(((-6, 15, 6.5), (3, 17, 8), (11, 15, 6))):
        S.sphere(f"hill{k}", (x, y, -2.8), (r, 4, 5.0), (0.50, 0.67, 0.39) if k % 2 else (0.54, 0.70, 0.42))
    total, gaps, steps, posts = 0.0, [], [], []
    for i, (p, q) in enumerate(zip(primes, primes[1:] + [END])):
        gaps.append(math.log(p) - total)                    # just before the step
        total += math.log(p) / p
        gaps.append(math.log(p) - total)                    # and just after it
        S.box(f"step{p}", ((at(p) + at(q)) / 2, Y0, KZ * total / 2), (at(q) - at(p) - 0.004, 0.62, KZ * total), STONE_D if i % 2 else STONE, bevel=0.008)
        steps.append(f"step{p}")
        m = (p + q) / 2                                     # a post in the middle of the step, from the step up to the rail
        S.capsule(f"post{p}", (at(m), Y0, KZ * total), (at(m), Y0, KZ * math.log(m)), 0.012, RED_D)
        posts.append(f"post{p}")
    assert 0.3 < min(gaps) and max(gaps) < 1.5, f"the rail stays over the steps, and near them: {min(gaps)} {max(gaps)}"
    widths = [q - p for p, q in zip(primes, primes[1:])]
    assert len(set(widths)) >= 4, "wide and narrow steps"
    C.tube("rail", [(at(2 + (END - 2) * i / 60), Y0, KZ * math.log(2 + (END - 2) * i / 60)) for i in range(61)], 0.026, RED)
    C.tla((-1.98, 0.35, 0), 1.10, facing=16)
    Y.tail_out(-1)
    C.mac((-1.12, -0.55, 0), 0.48, facing=30, aim_r=(20, 14, 0), aim_l=(20, 14, 0), mood="curious")
    every = steps + ["rail"] + posts
    return {"gap": 40, "every": every, "least": {n: 0.45 for n in steps + posts},
            "out": {"primes": primes, "scale": "one for the stair and the rail", "leastGap": round(min(gaps), 3), "greatestGap": round(max(gaps), 3)}}


if __name__ == "__main__":
    C.SKY = (0.84, 0.93, 0.98)
    hero.run(NAME, build, ((0.0, -5.1, 1.55), (0.0, 0.0, 0.98), 36), (0.6, -0.4, 0.7))
