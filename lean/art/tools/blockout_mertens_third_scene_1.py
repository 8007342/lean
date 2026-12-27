"""Block-out for scene-1 of `mertens-third`: -log(1 - 1/p) = 1/p + r_p, summed over the primes up to 100000, as two heaps of seeds.

The volumes of the heaps are as the two sums, computed by the program. The small one stands under an upturned glass.

    blender-python lean/art/tools/blockout_mertens_third_scene_1.py OUT_DIR [--draft]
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

NAME, X, TOP, BIG = "mertens-third-scene-1", 100000, 0.62, 0.36
SEED, SEED2, WOOD = (0.95, 0.74, 0.24), (0.86, 0.62, 0.18), (0.34, 0.22, 0.15)


def sums():
    sieve = bytearray([1]) * (X + 1)
    for p in range(2, int(X ** 0.5) + 1):
        if sieve[p]:
            sieve[p * p::p] = bytes(len(range(p * p, X + 1, p)))
    primes = [p for p in range(2, X + 1) if sieve[p]]
    assert len(primes) == 9592
    main, rest = math.fsum(1 / p for p in primes), math.fsum(-math.log1p(-1 / p) - 1 / p for p in primes)
    assert 2.70 < main < 2.71 and 0.315 < rest < 0.316
    return main, rest


def heap(name, x, y, r):
    """A cone of seeds as one object: the height is 0.5 of the radius."""
    v, f, n = [], [], 40
    h = 0.5 * r
    v = [(x + r * math.cos(2 * math.pi * i / n), y + r * math.sin(2 * math.pi * i / n), TOP) for i in range(n)] + [(x, y, TOP + h)]
    f = [(i, (i + 1) % n, n) for i in range(n)]
    Y.mesh(name, v, f, SEED2)
    s, v, f = 0.019, [], []
    count = int(2.2 * (r / s) ** 2 / 2.6)
    for k in range(count):                                  # seeds all over it, by the golden angle
        q = math.sqrt((k + 0.5) / count) * (r + 0.004)
        a = k * 2.39996
        c = Vector((x + q * math.cos(a), y + q * math.sin(a), TOP + h * (1 - q / r) + 0.006))
        b = len(v)
        for j in range(3):
            t = math.pi * (j + 1) / 4
            v += [tuple(c + Vector((s * math.sin(t) * math.cos(a + math.pi * i / 4), 0.8 * s * math.sin(t) * math.sin(a + math.pi * i / 4), 0.75 * s * math.cos(t)))) for i in range(8)]
        f += [(b + 8 * j + i, b + 8 * j + 8 + i, b + 8 * j + 8 + (i + 1) % 8, b + 8 * j + (i + 1) % 8) for j in range(2) for i in range(8)] + [tuple(range(b, b + 8))]
    Y.mesh(name + "-seeds", v, f, SEED)
    return [name, name + "-seeds"]


def build():
    main, rest = sums()
    small = BIG * (rest / main) ** (1 / 3)
    assert abs((small / BIG) ** 3 - rest / main) < 1e-9
    C.start(False)
    S.box("garden", (0, 14, -0.1), (60, 32, 0.2), (0.56, 0.72, 0.42), bevel=0)
    for i in range(-6, 7):
        S.sphere(f"bush{i}", (0.95 * i, 4.6 + 0.3 * (i % 2), 0.35), (0.75, 0.4, 0.62), (0.36, 0.56, 0.36) if i % 2 else (0.42, 0.62, 0.38))
    S.box("shed-floor", (0, -0.2, 0.005), (4.6, 3.4, 0.01), (0.62, 0.48, 0.34), bevel=0)
    for x in (-1.95, 1.95):                                 # the open shed: two posts and a beam
        S.box(f"shed-post{x}", (x, 1.35, 1.25), (0.13, 0.13, 2.5), (0.46, 0.31, 0.20), bevel=0.01)
    S.box("shed-beam", (0, 1.35, 2.42), (4.6, 0.14, 0.16), (0.46, 0.31, 0.20), bevel=0.01)
    S.box("bench-top", (0, 0, TOP - 0.04), (2.7, 0.95, 0.08), WOOD, bevel=0.012)
    for x in (-1.18, 1.18):
        S.box(f"bench-leg{x}", (x, 0, (TOP - 0.08) / 2), (0.12, 0.78, TOP - 0.08), (0.28, 0.18, 0.12), bevel=0.01)
    a, b = Vector((-0.42, -0.06, 0)), Vector((0.52, -0.10, 0))
    every = heap("large", a.x, a.y, BIG) + heap("small", b.x, b.y, small)
    r, h = small + 0.045, 0.30                              # an upturned glass, drawn by its edges
    glass = []
    for n, z, q in (("glass-rim", 0.008, r), ("glass-bottom", h, 0.86 * r)):
        C.torus(n, (b.x, b.y, TOP + z), q, 0.007, (0.74, 0.90, 0.88))
        glass.append(n)
    cam = Vector((0.05, -3.5)) - Vector((b.x, b.y))
    side = Vector((-cam.y, cam.x)).normalized()
    for k, s in enumerate((-1, 1)):
        d = side * s
        S.capsule(f"glass-side{k}", (b.x + r * d.x, b.y + r * d.y, TOP + 0.008), (b.x + 0.86 * r * d.x, b.y + 0.86 * r * d.y, TOP + h), 0.007, (0.74, 0.90, 0.88))
        glass.append(f"glass-side{k}")
    C.mac((0.93, 0.08, TOP), 0.50, facing=-38, aim_r=(64, 4, 0), aim_l=(24, 18, 0), mood="proud")
    print("guard", Y.reach(-1, (b.x + 0.12, b.y + 0.03, TOP + h + 0.04), "mac"))
    C.tla((-0.40, 0.80, 0), 1.20, facing=0, tail=92)
    Y.apron((0.86, 0.80, 0.64), (0.76, 0.68, 0.50))
    Y.look_down(-6)
    print("hand left", Y.reach(1, (0.05, 0.42, TOP + 0.20)))
    q = Y.world("tla-hand1")
    S.capsule("scoop-handle", q, q + Vector((0.03, -0.17, -0.05)), 0.014, (0.70, 0.50, 0.30))
    o = Y.lathe("scoop", (0, 0, 0), [(0, 0), (0.035, 0.005), (0.058, 0.035), (0.052, 0.036), (0.030, 0.012), (0, 0.010)], (0.70, 0.50, 0.30), 28)
    o.location = q + Vector((0.035, -0.22, -0.09))
    return {"every": every, "over": every + glass, "bare": every, "least": {"large": 0.0, "small": 0.0, "small-seeds": 0.5},
            "out": {"primesUpTo": X, "sumOfOneOverP": round(main, 5), "sumOfTheRest": round(rest, 5), "heaps": 2, "volumeRatio": round(main / rest, 3), "radii": [BIG, round(small, 4)], "glasses": 1}}


if __name__ == "__main__":
    C.SKY = (0.84, 0.94, 0.98)
    hero.run(NAME, build, ((0.05, -3.5, 2.05), (0.05, 0.15, 0.88), 40), (0.2, -0.4, 0.9), size=hero.SCENE)
