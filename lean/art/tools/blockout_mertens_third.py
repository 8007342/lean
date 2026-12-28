"""Block-out for the hero of `mertens-third`: five sieves, one for each prime 2, 3, 5, 7, 11, and what is left in the jar below each.

The level in a jar is the product of (1 - 1/p) over the primes so far: 1/2, 1/3, 4/15, 8/35, 16/77 of a full jar.

    blender-python lean/art/tools/blockout_mertens_third.py OUT_DIR [--draft]
"""
import math
import os
import sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import bpy  # noqa: E402
from mathutils import Vector  # noqa: E402
import blockout_classics as C  # noqa: E402
import courtyard as Y  # noqa: E402
import hero  # noqa: E402
import scene as S  # noqa: E402

NAME, TOP, H, R, DX, X0, YJ = "mertens-third", 0.62, 0.50, 0.115, 0.37, -0.42, -0.10
SEED, SEED_D, WOOD, WOOD_L, GLASS = (0.95, 0.74, 0.24), (0.84, 0.60, 0.17), (0.34, 0.22, 0.15), (0.62, 0.45, 0.29), (0.74, 0.90, 0.88)


def seeds(name, x, y, z, r, h):
    """A round heap of seeds with a flat top, in the shape of the jar: a core, and seeds over its side and its top."""
    S.cyl(f"{name}-core", (x, y, z + h / 2), r, h, SEED_D)
    s, spots = 0.015, []
    rows = max(2, round(h / (1.75 * s)))
    for j in range(rows):
        n = round(2 * math.pi * r / (2.1 * s))
        spots += [(r * math.cos(2 * math.pi * (i + 0.5 * (j % 2)) / n), r * math.sin(2 * math.pi * (i + 0.5 * (j % 2)) / n), h * (j + 0.5) / rows) for i in range(n)]
    m = round(0.8 * (r / s) ** 2)
    spots += [(r * math.sqrt((k + 0.5) / m) * math.cos(2.39996 * k), r * math.sqrt((k + 0.5) / m) * math.sin(2.39996 * k), h) for k in range(m)]
    v, f = [], []
    for a, b, c in spots:                                   # a seed is an octahedron with a waist: small, and one object for all
        k = len(v)
        v += [(x + a + s, y + b, z + c), (x + a, y + b + s, z + c), (x + a - s, y + b, z + c), (x + a, y + b - s, z + c), (x + a, y + b, z + c + 0.8 * s), (x + a, y + b, z + c - 0.8 * s)]
        f += [(k + i, k + (i + 1) % 4, k + 4) for i in range(4)] + [(k + (i + 1) % 4, k + i, k + 5) for i in range(4)]
    Y.mesh(name, v, f, SEED)
    return [name, f"{name}-core"]


def build():
    left, v = [], Fraction(1)
    for p in (2, 3, 5, 7, 11):
        v *= 1 - Fraction(1, p)
        left.append(v)
    assert left == [Fraction(1, 2), Fraction(1, 3), Fraction(4, 15), Fraction(8, 35), Fraction(16, 77)]
    drops = [a - b for a, b in zip([Fraction(1)] + left, left)]
    assert all(b < a for a, b in zip(drops, drops[1:])) and left[-1] > 0, "each sieve takes less than the one before, and something is left"
    C.start(False)
    S.box("garden", (0, 14, -0.1), (60, 32, 0.2), (0.56, 0.72, 0.42), bevel=0)
    for i in range(-7, 8):
        S.sphere(f"bush{i}", (1.05 * i, 5.4 + 0.3 * (i % 2), 0.35), (0.8, 0.4, 0.66), (0.36, 0.56, 0.36) if i % 2 else (0.42, 0.62, 0.38))
    S.box("shed-floor", (0, 0.2, 0.005), (7.0, 4.2, 0.01), (0.62, 0.48, 0.34), bevel=0)
    for x in (-2.45, 2.45):
        S.box(f"shed-post{x}", (x, 2.1, 1.35), (0.14, 0.14, 2.7), (0.46, 0.31, 0.20), bevel=0.01)
    S.box("shed-beam", (0, 2.1, 2.42), (7.0, 0.15, 0.17), (0.46, 0.31, 0.20), bevel=0.01)
    S.box("bench-top", (0.42, 0, TOP - 0.04), (2.80, 0.80, 0.08), WOOD, bevel=0.012)
    for x in (-0.82, 1.66):
        S.box(f"bench-leg{x}", (x, 0, (TOP - 0.08) / 2), (0.12, 0.64, TOP - 0.08), (0.28, 0.18, 0.12), bevel=0.01)
    every, more, zs = [], [], TOP + 0.66
    for i, v in enumerate(left):
        x = X0 + DX * i
        got = seeds(f"seeds{i}", x, YJ, TOP + 0.012, 0.90 * R, float(v) * H)
        every.append(got[0])
        more.append(got[1])
        for n, z in (("foot", 0.008), ("rim", H)):
            more.append(C.torus(f"jar{i}-{n}", (x, YJ, TOP + z), R, 0.008, GLASS).name)
        for s in (-1, 1):
            more.append(S.capsule(f"jar{i}-side{s}", (x + s * R, YJ, TOP + 0.008), (x + s * R, YJ, TOP + H), 0.007, GLASS).name)
        S.cyl(f"sieve{i}", (x, YJ, zs), 0.145, 0.085, WOOD_L)
        S.cyl(f"mesh{i}", (x, YJ, zs + 0.0435), 0.127, 0.004, (0.88, 0.88, 0.83))
        every.append(f"sieve{i}")
        more.append(f"mesh{i}")
        for a in range(-2, 3):
            w = math.sqrt(0.127 ** 2 - (0.045 * a) ** 2)
            more += [S.capsule(f"wire{i}{a}", (x + 0.045 * a, YJ - w, zs + 0.048), (x + 0.045 * a, YJ + w, zs + 0.048), 0.003, (0.45, 0.45, 0.42)).name,
                     S.capsule(f"wirex{i}{a}", (x - w, YJ + 0.045 * a, zs + 0.048), (x + w, YJ + 0.045 * a, zs + 0.048), 0.003, (0.45, 0.45, 0.42)).name]
        more.append(S.capsule(f"arm{i}", (x, YJ + 0.13, zs), (x, 0.24, zs), 0.014, WOOD).name)
    a, b = X0 - 0.06, X0 + 4 * DX + 0.06                    # the rack: it ends inside the outer sieves
    more.append(S.box("rack", ((a + b) / 2, 0.25, zs), (b - a, 0.05, 0.06), WOOD).name)
    for k, x in enumerate((a, b)):
        more.append(S.box(f"rack-post{k}", (x, 0.25, TOP + 0.33), (0.05, 0.05, 0.66), WOOD).name)
    C.mac((1.56, -0.02, TOP), 0.46, facing=-34, aim_r=(20, 14, 0), aim_l=(20, 14, 0), mood="happy")
    C.tla((-1.52, 0.50, 0), 1.02, facing=22)
    Y.tail_out(-1)
    Y.apron((0.86, 0.80, 0.64), (0.76, 0.68, 0.50))
    return {"gap": 40, "every": every, "over": every + more, "bare": every + more,
            "out": {"primes": [2, 3, 5, 7, 11], "leftInEachJar": [str(v) for v in left], "jars": 5, "sieves": 5}}


if __name__ == "__main__":
    C.SKY = (0.84, 0.94, 0.98)
    hero.run(NAME, build, ((-0.07, -4.4, 1.75), (-0.07, 0.05, 0.90), 39), (0.2, -0.4, 0.9))
