"""Block-out for the hero of `mertens-second`: a path up a hill, seen from the side. Stretch k climbs by 1/p for the prime p number k.

    blender-python lean/art/tools/blockout_mertens_second.py OUT_DIR [--draft]

All stretches are equally wide, and their climbs are to scale: 1/2, 1/3, 1/5, 1/7, 1/11, 1/13, ... One looks from the side, from far away, so the heights in the
picture are the heights of the sums. The hill goes on into the haze, and no top is drawn.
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

NAME, K, DX, X0, SLOPE = "mertens-second", 2.3, 0.98, -3.25, 0.42
OCHRE, GRASS, BENCH, FLAG, HAZE = (0.86, 0.68, 0.42), (0.68, 0.70, 0.42), (0.50, 0.32, 0.20), (0.86, 0.32, 0.22), (0.97, 0.87, 0.70)


def check_numbers():
    primes = [p for p in range(2, 40) if all(p % d for d in range(2, p))]
    up = [K / p for p in primes]
    assert primes[:6] == [2, 3, 5, 7, 11, 13] and all(0 < b < a for a, b in zip(up, up[1:]))
    return primes, up


def build():
    primes, up = check_numbers()
    C.start(False)
    C.SKY = HAZE                                            # the haze is the background, and the hill fades into it
    P = [Vector((X0, 0, 0))]
    for u in up:
        P.append(P[-1] + Vector((DX, 0, u)))
    fade = lambda c, k: tuple(x + (h - x) * min(1, max(0, (k - 5.2) / 1.8)) for x, h in zip(c, HAZE))
    side = lambda p, y, up=0.0: (p.x, y, p.z + SLOPE * y + up)
    v, f, cuts = [(X0 - 4, -16, -16 * SLOPE - 0.2), (X0 - 4, 0.55, 0.55 * SLOPE - 0.2)], [], 6
    for k in range(len(P) - 1):                             # one hill, whose colour goes over into the haze step by step
        for j in range(cuts):
            q = P[k].lerp(P[k + 1], j / cuts)
            v += [side(q, -16), side(q, 0.55)]
    f = [(2 * i, 2 * i + 2, 2 * i + 3, 2 * i + 1) for i in range(len(v) // 2 - 1)]
    hill = Y.mesh("hill", v, f, GRASS)
    for i, p in enumerate(hill.data.polygons):
        if i > 5 * cuts:
            m = S.mat(fade(GRASS, (i - 1) / cuts))
            if m.name not in hill.data.materials:
                hill.data.materials.append(m)
            p.material_index = hill.data.materials.find(m.name)
    ways = []
    for k in range(8):
        a, b = P[k], P[k + 1]
        Y.mesh(f"way{k}", [side(a, -0.17, 0.012), side(b, -0.17, 0.012), side(b, 0.17, 0.012), side(a, 0.17, 0.012)], [(0, 1, 2, 3)], fade(OCHRE, k + 0.3))
        ways.append(f"way{k}")
    flags = []
    for k in range(1, 7):                                   # a bench at each turn, and a flag at the first five
        p = P[k]
        q = Vector(side(p, 0.34))
        S.box(f"bench{k}", q + Vector((-0.02, 0, 0.17)), (0.40, 0.14, 0.035), BENCH, bevel=0.008)
        for t in (-1, 1):
            S.box(f"bench-leg{k}{t}", q + Vector((t * 0.15 - 0.02, 0, 0.06)), (0.03, 0.12, 0.2), BENCH, bevel=0.004)
        if k < 6:
            q = Vector(side(p, -0.20))
            S.capsule(f"stick{k}", q - Vector((0, 0, 0.03)), q + Vector((0, 0, 0.62)), 0.014, (0.40, 0.26, 0.16))
            C.poly(f"flag{k}", [q + Vector((0.01, -0.005, 0.61)), q + Vector((0.01, -0.005, 0.42)), q + Vector((0.27, -0.01, 0.515))], FLAG, 0.012)
            flags += [f"stick{k}", f"flag{k}"]
    q = Vector(side(P[6], -0.10))                           # Mācron plants the sixth flag
    C.mac(q + Vector((0.02, 0, 0.01)), 0.56, facing=10, aim_r=(20, 14, 0), aim_l=(70, 50, 0))
    h = Y.world("mac-hand_l")
    S.capsule("stick6", h + Vector((0, -0.02, -0.22)), h + Vector((0, -0.02, 0.43)), 0.014, (0.40, 0.26, 0.16))
    C.poly("flag6", [h + Vector((0.01, -0.025, 0.42)), h + Vector((0.01, -0.025, 0.23)), h + Vector((0.27, -0.03, 0.325))], FLAG, 0.012)
    p = Vector(side(P[5].lerp(P[6], 0.44), 0.02))           # Tlatoāni is on the sixth stretch, so five turns are passed
    C.tla(p, 0.92, facing=24, aim_l=(24, 14, 0), aim_r=(56, 30, 0), tail=66)
    Y.look_down(-12)
    body = bpy.data.objects["tla-body"]
    o = S.cyl("hat", (0, 0, 0), 0.24, 0.03, (0.92, 0.78, 0.46), verts=48)
    o.parent, o.location = body, (0, 0.20, 0.58)
    o.rotation_euler = (math.radians(80), 0, 0)
    h = Y.world("tla-hand-1")
    x, y = h.x, h.y - 0.04
    foot = Vector(side(Vector((x, 0, P[5].z)), y)).z
    S.capsule("staff", (x, y, foot), (x, y, h.z + 0.34), 0.016, (0.55, 0.38, 0.24))
    ribbons = []
    for i in range(5):
        S.cyl(f"ribbon{i}", (x, y, h.z + 0.30 - 0.042 * i), 0.026, 0.024, ((0.86, 0.32, 0.22), (0.96, 0.78, 0.30))[i % 2])
        ribbons.append(f"ribbon{i}")
    every = ways[:7] + flags + ["stick6", "flag6"] + ribbons
    return {"every": every, "over": every, "bare": flags + ["stick6", "flag6"] + ribbons, "least": {"way6": 0.4},
            "out": {"primes": primes[:8], "climbs": [round(u, 4) for u in up[:8]], "flagsStanding": 5, "flagsInHand": 1, "ribbons": 5}}


def after():
    z, x, rows = 0.0, X0, []
    for p in (2, 3, 5, 7, 11, 13):
        a = hero.on_picture((x, 0, z))
        x, z = x + DX, z + K / p
        b = hero.on_picture((x, 0, z))
        rows.append((round((b[0] - a[0]) * S.W, 1), round((b[1] - a[1]) * S.H, 1)))
    print("width and climb in pixels", rows)
    up = [c for _, c in rows]
    assert all(0 < b < a for a, b in zip(up, up[1:])) and max(w for w, _ in rows) < 1.04 * min(w for w, _ in rows)
    assert all(abs(c / up[0] * p / 2 - 1) < 0.10 for c, p in zip(up, (2, 3, 5, 7, 11, 13))), "in the picture too the climbs are as 1/p"
    return {"widthAndClimbPx": rows}


if __name__ == "__main__":
    hero.run(NAME, build, ((-0.05, -19.0, 1.95), (-0.05, 0.0, 1.62), 80), (-0.35, -0.75, 0.55), after)
