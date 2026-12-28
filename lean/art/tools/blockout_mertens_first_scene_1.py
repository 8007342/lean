"""Block-out for scene-1 of `mertens-first`: the prime factors of n!, sorted into piles, and the whole heap on a scale. Here n = 10.

10! = 2^8 * 3^4 * 5^2 * 7: piles of 8, 4, 2 and 1 tiles, counted by the program with Legendre's formula and compared with the product. The heap in the pan has the
same 15 tiles. The stair behind is exact too: at each prime p up to 31 it climbs by (log p) / p, and the rail is log x.

    blender-python lean/art/tools/blockout_mertens_first_scene_1.py OUT_DIR [--draft]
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

NAME, N = "mertens-first-scene-1", 10
TILE = ((0.86, 0.58, 0.42), (0.88, 0.76, 0.48), (0.58, 0.72, 0.60), (0.62, 0.62, 0.78))


def factors(n):
    out = {}
    for p in [p for p in range(2, n + 1) if all(p % d for d in range(2, p))]:
        q, e = p, 0
        while q <= n:
            e, q = e + n // q, q * p
        out[p] = e
    assert math.prod(p ** e for p, e in out.items()) == math.factorial(n)
    return out


def build():
    ex = factors(N)
    assert ex == {2: 8, 3: 4, 5: 2, 7: 1} and list(ex.values()) == sorted(ex.values(), reverse=True)
    C.start(False)
    S.box("lawn", (0, 6, -0.1), (40, 26, 0.2), (0.56, 0.72, 0.42), bevel=0)
    S.sphere("hill", (4.0, 12, -2.6), (10, 6, 5.6), (0.50, 0.67, 0.39))
    primes, h, x1 = [p for p in range(2, 32) if all(p % d for d in range(2, p))], 0.0, lambda p: -1.9 + 0.17 * p       # the stair in the background
    for p, q in zip(primes, primes[1:] + [34]):
        h += math.log(p) / p
        S.box(f"step{p}", ((x1(p) + x1(q)) / 2, 2.6, 0.55 * h / 2), (x1(q) - x1(p), 0.8, 0.55 * h), (0.68, 0.67, 0.64) if primes.index(p) % 2 else (0.74, 0.73, 0.70), bevel=0.01)
    gap = [math.log(p) - sum(math.log(q) / q for q in primes if q <= p) for p in primes]
    assert max(gap) - min(gap) < 1.0, "the rail stays near the steps"
    C.tube("rail", [(x1(1 + 0.5 * i + 1), 2.24, 0.55 * math.log(1 + 0.5 * i + 1) + 0.42) for i in range(63)], 0.026, (0.80, 0.24, 0.20))
    for p in primes[::2]:
        S.capsule(f"rail-post{p}", (x1(p) + 0.05, 2.24, 0), (x1(p) + 0.05, 2.24, 0.55 * math.log(p + 0.3) + 0.42), 0.014, (0.62, 0.20, 0.18))
    every = []
    for i, (p, e) in enumerate(ex.items()):                 # the piles, from left to right
        x = -1.42 + 0.47 * i
        for k in range(e):
            S.box(f"tile{p}-{k}", (x + 0.012 * (-1) ** k, -0.55, 0.036 + 0.072 * k), (0.27, 0.27, 0.066), TILE[i], rot=(0, 0, 4 * (-1) ** k), bevel=0.010)
            every.append(f"tile{p}-{k}")
    sx, sy = 1.18, -0.10                                    # the hanging scale: a post with an arm, a dial without digits, a pan on three cords
    S.box("scale-post", (sx + 0.66, sy + 0.12, 0.98), (0.09, 0.09, 1.96), (0.50, 0.35, 0.23), bevel=0.01)
    S.box("scale-arm", (sx + 0.30, sy + 0.12, 1.92), (0.86, 0.08, 0.08), (0.50, 0.35, 0.23), bevel=0.01)
    S.capsule("hook", (sx, sy + 0.10, 1.90), (sx, sy, 1.72), 0.012, (0.35, 0.35, 0.38))
    for n, r, y, col in (("dial", 0.18, 0.0, (0.76, 0.60, 0.34)), ("dial-face", 0.15, -0.035, (0.96, 0.94, 0.88))):
        o = S.cyl(n, (sx, sy + y, 1.56), r, 0.06, col)
        o.rotation_euler = (math.radians(90), 0, 0)
    S.capsule("pointer", (sx, sy - 0.075, 1.56), (sx + 0.075, sy - 0.075, 1.49), 0.009, (0.72, 0.22, 0.18))
    pan = 0.62
    for k in range(3):
        a = math.radians(90 + 120 * k)
        S.capsule(f"pan-cord{k}", (sx, sy, 1.38), (sx + 0.37 * math.cos(a), sy + 0.30 * math.sin(a), pan + 0.10), 0.007, (0.55, 0.40, 0.25))
    o = Y.lathe("pan", (0, 0, 0), [(0, 0), (0.22, 0.0), (0.36, 0.06), (0.39, 0.11), (0.365, 0.11), (0.33, 0.07), (0.2, 0.02), (0, 0.02)], (0.80, 0.64, 0.36), 48)
    o.location, o.scale = (sx, sy, pan), (1, 0.82, 1)
    colors, heap = [i for i, e in enumerate(ex.values()) for _ in range(e)], []
    order = [colors[(7 * i) % 15] for i in range(15)]
    k = order.index(3)
    order[k], order[14] = order[14], 3                      # the only violet tile lies on top, so that one finds all four colours
    for i in range(15):                                     # the same 15 tiles as one heap: 7 below, then 5, 2 and 1
        ring, j, m = (0, i, 7) if i < 7 else (1, i - 7, 5) if i < 12 else (2, i - 12, 2) if i < 14 else (3, 0, 1)
        a, r = 2 * math.pi * j / m + 0.5 * ring, (0.205, 0.125, 0.055, 0.0)[ring]
        S.box(f"heap{i}", (sx + r * math.cos(a), sy + 0.82 * r * math.sin(a), pan + 0.085 + 0.080 * ring + 0.01 * (j % 2)), (0.16, 0.16, 0.05), TILE[order[i]], rot=(14 * math.sin(a), -14 * math.cos(a), 31 * i), bevel=0.008)
        heap.append(f"heap{i}")
    x = -1.42 + 0.47
    C.mac((x + 0.02, -0.02, 0), 0.62, facing=2, aim_r=(20, 14, 0), aim_l=(60, 10, 0))
    print("chalk hand", Y.reach(1, (x + 0.17, -0.42, 0.33), "mac"))
    hand = Y.world("mac-hand_l")
    S.capsule("chalk", hand, hand + Vector((-0.03, -0.06, -0.05)), 0.014, (0.98, 0.98, 0.96))
    C.tla((0.48, 0.30, 0), 1.16, facing=20, tail=-78)
    print("hand left", Y.reach(1, (sx - 0.34, sy + 0.02, pan + 0.14)))
    Y.look_down(2)
    return {"held": [(1, "tla")], "every": every, "over": every + heap + ["pan", "pan-cord0", "pan-cord1", "pan-cord2"], "bare": every + heap + ["pan", "pan-cord0", "pan-cord1", "pan-cord2"], "least": {n: 0.35 for n in every},
            "out": {"n": N, "piles": ex, "tilesInThePiles": sum(ex.values()), "tilesInTheHeap": len(heap), "scales": 1, "heaps": 1}}


if __name__ == "__main__":
    C.SKY = (0.86, 0.94, 0.98)
    hero.run(NAME, build, ((0.10, -4.5, 1.95), (0.10, 0.0, 0.86), 37), (0.6, -0.4, 0.7), size=hero.SCENE)
