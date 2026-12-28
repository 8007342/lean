"""The old garden wall of `zeta-classical-zero-free`: leaves, white flowers, and the bare strip on the right, for scenes of that theme.

The wall is the critical strip, standing up, and its right edge is the line with real part 1. A height z stands for t = 10 ** (1 + z / ZUNIT), so the
bare strip, c / log t wide, gets thinner as 1 / (1 + z / ZUNIT): slowly, and it never closes. The left edge of the wall is outside the picture. The places of the
flowers are invented. The theorem does not say where zeros are, only where there are none.
"""
import math
import random

from mathutils import Vector

import courtyard as Y
import scene as S

FRONT, RIGHT, W0, ZUNIT = 0.80, 1.95, 0.62, 1.25
LEAF, LEAF2, LEAF3, BARE, WHITE, HEART = (0.40, 0.55, 0.30), (0.35, 0.50, 0.27), (0.46, 0.61, 0.34), (0.90, 0.84, 0.70), (0.99, 0.98, 0.96), (0.98, 0.80, 0.30)


def width(z):
    return W0 / (1 + z / ZUNIT)


def flower(name, c, r=0.062, flat=False):
    """Six petals as one object, and a heart. It faces the viewer, or lies flat."""
    c, vs, fs = Vector(c), [], []
    for k in range(6):
        a = math.pi * k / 3 + 0.3
        u, v = math.cos(a), math.sin(a)
        n = len(vs)
        for q in range(10):
            t = 2 * math.pi * q / 10
            x, y = 0.60 * r * u + 0.44 * r * math.cos(t), 0.60 * r * v + 0.44 * r * math.sin(t)
            vs.append(c + (Vector((x, y, 0.002 * k)) if flat else Vector((x, -0.002 * k, y))))
        fs.append(tuple(range(n, n + 10)))
    Y.mesh(name, vs, fs, WHITE)
    S.sphere(name + "-heart", c + (Vector((0, 0, 0.012)) if flat else Vector((0, -0.016, 0))), (0.30 * r,) * 3, HEART)
    return [name, name + "-heart"]


def behind(cam, p, r):
    """The circle on the wall that a ball at p with radius r hides from the camera, as (x, z, r)."""
    k = (FRONT - 0.035 - cam[1]) / (p[1] - cam[1])
    return cam[0] + k * (p[0] - cam[0]), cam[2] + k * (p[2] - cam[2]), k * r


def wall(keep_free=(), seed=5, top=4.6, count=26, friends=()):
    """The wall with its strip. keep_free is a list of (x, z, r) without flowers.
    `friends` is the same for the places behind the friends: leaves grow there, but no flower may touch a friend. Returns the names of the flowers and of the strip."""
    S.box("wall", (RIGHT - 4, FRONT + 0.15, top / 2), (8, 0.3, top), LEAF, bevel=0)
    zs = [top * i / 30 for i in range(31)]
    ws = [width(z) for z in zs]
    assert all(0 < b < a for a, b in zip(ws, ws[1:])), "thinner and thinner, and never closed"
    v = [q for z, w in zip(zs, ws) for q in ((RIGHT - w, FRONT - 0.012, z), (RIGHT, FRONT - 0.012, z))]
    Y.mesh("strip", v, [(2 * i, 2 * i + 1, 2 * i + 3, 2 * i + 2) for i in range(30)], BARE)
    rnd = random.Random(seed)
    free = lambda x, z, m: all((x - a) ** 2 + (z - b) ** 2 > (r + m) ** 2 for a, b, r in keep_free)
    for i in range(420):                                    # leaves
        x, z = rnd.uniform(-3.4, RIGHT), rnd.uniform(0.05, 3.4)
        if x + 0.12 < RIGHT - width(z) and free(x, z, 0.12):
            o = S.sphere(f"wleaf{i}", (x, FRONT - 0.005, z), (0.085, 0.014, 0.048), (LEAF2, LEAF3)[i % 2])
            o.rotation_euler = (0, rnd.uniform(-1.2, 1.2), 0)
    names, spots = [], []
    while len(spots) < count:
        x, z = rnd.uniform(-2.6, RIGHT), rnd.uniform(0.15, 3.0)
        if x + 0.10 < RIGHT - width(z) and free(x, z, 0.10) and all((x - a) ** 2 + (z - b) ** 2 > (r + 0.10) ** 2 for a, b, r in friends) and all((x - a) ** 2 + (z - b) ** 2 > 0.16 for a, b in spots):
            spots.append((x, z))
            names += flower(f"flower{len(spots)}", (x, FRONT - 0.035, z))
    assert all(x + 0.062 < RIGHT - width(z) for x, z in spots), "no flower in the bare strip"
    return names, ["strip"]
