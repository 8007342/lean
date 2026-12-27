"""Block-out for the hero of `mertens-second`: a zigzag path up a hill. Stretch k climbs by 1/p for the prime p number k.

    blender-python lean/art/tools/blockout_mertens_second.py OUT_DIR [--draft]

The heights are to scale with each other: 1/2, 1/3, 1/5, 1/7, 1/11, 1/13, ... Every stretch goes equally far to the side and equally far back.
The hill is made of the triangles between the turns, so the path lies on it exactly. It goes on into the haze, and no top is drawn.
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

NAME, K, DX, DY, Y0 = "mertens-second", 2.2, 1.75, 0.66, -1.75
OCHRE, GRASS, BENCH, FLAG, HAZE = (0.86, 0.68, 0.42), (0.68, 0.70, 0.42), (0.50, 0.32, 0.20), (0.86, 0.32, 0.22), (0.97, 0.87, 0.70)


def check_numbers():
    primes = [p for p in range(2, 80) if all(p % d for d in range(2, p))]
    up = [K / p for p in primes]
    assert primes[:6] == [2, 3, 5, 7, 11, 13] and all(0 < b < a for a, b in zip(up, up[1:]))
    return primes, up


def build():
    primes, up = check_numbers()
    C.start(False)
    P = [Vector((-DX, Y0, 0.0))]
    for k, u in enumerate(up):
        P.append(Vector((DX if k % 2 == 0 else -DX, Y0 + DY * (k + 1), P[-1].z + u)))
    out = [Vector((math.copysign(9, p.x), p.y, p.z - 0.25)) for p in P]
    n = len(P)
    f = [(k, k + 1, k + 2) if k % 2 == 0 else (k + 1, k, k + 2) for k in range(n - 2)]
    f += [(n + k, k, k + 2, n + k + 2) if P[k].x < 0 else (k, n + k, n + k + 2, k + 2) for k in range(n - 2)]
    v = [tuple(p) for p in P + out] + [(-9, -6, -0.35), (9, -6, -0.35), (9, Y0, -0.1)]
    m = 2 * n
    f += [(m, m + 1, m + 2, 1, 0, n), (m + 2, n + 1, 1)]
    C.SKY = HAZE                                            # the haze is the background, and the hill fades into it
    fade = lambda c, k: tuple(x + (h - x) * min(1, max(0, (k - 4) / 6)) for x, h in zip(c, HAZE))
    side = n - 2                                            # the triangles come first, then the outer parts, both in the order of the turns
    for k in range(n - 2):
        Y.mesh(f"hill{k}", v, [f[k], f[side + k]], fade(GRASS, k))
    Y.mesh("hill-foot", v, f[2 * side:], GRASS)
    stretches = []
    for k in range(n - 1):
        a, b, e, lift = P[k], P[k + 1], 0.10, Vector((0, 0, 0.02))      # one half lies in the triangle above it, one in the triangle below
        above = P[k + 2] if k + 2 < n else a + Vector((0, 2 * DY, 0))
        below = P[k - 1] if k else Vector((DX, Y0 - DY, -0.1))
        o = Y.mesh(f"way{k}", [tuple(q + lift) for q in (a.lerp(below, e), b.lerp(below, e), b, a, b.lerp(above, e), a.lerp(above, e))], [(0, 1, 2, 3), (3, 2, 4, 5)], fade(OCHRE, k))
        stretches.append(o.name)
    flags = []
    for k in range(1, 7):                                   # a bench at each turn, and a flag at the first five
        p, s = P[k], 1 if P[k].x > 0 else -1
        S.box(f"bench{k}", p + Vector((s * 0.42, 0.02, 0.13)), (0.42, 0.15, 0.035), BENCH, bevel=0.008)
        for t in (-1, 1):
            S.box(f"bench-leg{k}{t}", p + Vector((s * 0.42 + t * 0.15, 0.02, 0.03)), (0.03, 0.12, 0.2), BENCH, bevel=0.004)
        if k < 6:
            q = p + Vector((s * 0.10, 0.0, 0))
            S.capsule(f"stick{k}", q + Vector((0, 0, -0.02)), q + Vector((0, 0, 0.52)), 0.012, (0.40, 0.26, 0.16))
            C.poly(f"flag{k}", [q + Vector((0.01, -0.005, 0.51)), q + Vector((0.01, -0.005, 0.35)), q + Vector((0.24, -0.02, 0.43))], FLAG, 0.012)
            flags += [f"stick{k}", f"flag{k}"]
    q = P[6]                                                # Mācron at the sixth turn
    C.mac(q + Vector((0.10, -0.03, 0.03)), 0.56, facing=12, aim_r=(20, 14, 0), aim_l=(98, 26, 0))
    h = Y.world("mac-hand_l")
    S.capsule("stick6", h + Vector((0, 0, -0.24)), h + Vector((0, 0, 0.26)), 0.012, (0.40, 0.26, 0.16))
    C.poly("flag6", [h + Vector((0.01, -0.005, 0.25)), h + Vector((0.01, -0.005, 0.09)), h + Vector((0.24, -0.02, 0.17))], FLAG, 0.012)
    p = P[5].lerp(P[6], 0.36)                               # Tlatoāni is on the sixth stretch
    C.tla(p + Vector((0, 0, 0.02)), 1.05, facing=-22, aim_l=(24, 14, 0), aim_r=(66, 26, 0), tail=66)
    head = bpy.data.objects["tla-head"]
    Y.look_down(-10)
    body = bpy.data.objects["tla-body"]
    o = S.cyl("hat", (0, 0, 0), 0.24, 0.03, (0.92, 0.78, 0.46), verts=48)
    o.parent, o.location = body, (0, 0.20, 0.58)
    o.rotation_euler = (math.radians(80), 0, 0)
    h = Y.world("tla-hand-1")
    S.capsule("staff", (h.x, h.y - 0.04, p.z), (h.x, h.y - 0.04, h.z + 0.34), 0.016, (0.55, 0.38, 0.24))
    ribbons = []
    for i in range(5):
        z = h.z + 0.30 - 0.042 * i
        S.cyl(f"ribbon{i}", (h.x, h.y - 0.04, z), 0.024, 0.022, ((0.86, 0.32, 0.22), (0.96, 0.78, 0.30))[i % 2])
        ribbons.append(f"ribbon{i}")
    ways = stretches[:9]
    every = ways + flags + ["stick6", "flag6"] + ribbons
    return {"every": every, "over": every, "bare": flags + ["stick6", "flag6"] + ribbons, "least": {**{w: 0.3 for w in ways[6:]}, "way4": 0.5, "way5": 0.35},
            "out": {"primes": primes[:9], "climbs": [round(u, 4) for u in up[:9]], "flagsStanding": 5, "flagsInHand": 1, "ribbons": 5}}


if __name__ == "__main__":
    hero.run(NAME, build, ((0.0, -7.8, 3.0), (0.0, 0.6, 1.55), 37), (-0.35, -0.75, 0.55))
