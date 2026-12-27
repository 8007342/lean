"""Block-out for the hero of `ns-mirror-walls`: two whirls of petals, mirror pictures of each other, and a clear line between them.

    blender-python lean/art/tools/blockout_ns_mirror_walls.py OUT_DIR
        # OUT_DIR/ns-mirror-walls.png (1600x1000), the exact layer of the petals, and OUT_DIR/counts.json

The petals follow a computed flow without divergence, with the stream function sin(pi x) cos(pi y / 1.6): it is its own mirror picture in the
line x = 0. Each petal at the right has its mirror picture at the left. Its round end goes ahead, and a thin wake follows it.
Asserted: the whirls turn in opposite ways; nothing flows across the line; beside the line both move along it in the same direction; the line is clear.
"""
import json
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bpy  # noqa: E402
from mathutils import Vector  # noqa: E402
import blockout_classics as C  # noqa: E402
import exact  # noqa: E402
import scene as S  # noqa: E402

NAME = "ns-mirror-walls"
HX, HY, WATER, CLEAR = 1.0, 0.8, -0.09, 0.085                # half sides of the basin, water level, half width of the clear strip
RINGS = ((0.93, 4), (0.74, 7), (0.45, 11))                   # value of the stream function on a ring, number of petals there
SAND, SAND_D, SAND_L, POOL, PETAL, PETAL_D, WAKE = (0.86, 0.72, 0.52), (0.77, 0.62, 0.43), (0.93, 0.82, 0.63), (0.2, 0.42, 0.4), (0.99, 0.78, 0.72), (0.96, 0.6, 0.58), (0.5, 0.68, 0.62)
GREEN, GREEN_D, PAPER, OAK, SHADE, SKY = (0.36, 0.56, 0.32), (0.24, 0.42, 0.24), (0.97, 0.95, 0.88), (0.55, 0.39, 0.25), (0.45, 0.34, 0.26), (0.98, 0.88, 0.68)


def flow(x, y):
    """Velocity: the stream function turned by a quarter."""
    return -math.pi / 1.6 * math.sin(math.pi * x) * math.sin(math.pi * y / 1.6), -math.pi * math.cos(math.pi * x) * math.cos(math.pi * y / 1.6)


def orbit(psi):
    """One closed path at the right side, as points at equal times."""
    x, y, dt = 0.5 + math.acos(psi) / math.pi, 0.0, 0.0004
    pts, turned = [], 0.0
    ang = math.atan2(y, x - 0.5)
    while abs(turned) < 2 * math.pi:
        pts.append((x, y))
        u, v = flow(x, y)
        um, vm = flow(x + u * dt / 2, y + v * dt / 2)
        x, y = x + um * dt, y + vm * dt
        a = math.atan2(y, x - 0.5)
        d = (a - ang + math.pi) % (2 * math.pi) - math.pi
        turned, ang = turned + d, a
    return pts, (1 if turned > 0 else -1)


def petal(name, x, y, u, v, side):
    """A small petal with the round end ahead. side = -1 mirrors it."""
    n = math.hypot(u, v)
    u, v = u / n, v / n
    pts = []
    for k in range(20):
        a = 2 * math.pi * k / 20
        f, w = 0.045 * math.cos(a), 0.026 * math.sin(a) * (1 + 0.55 * math.cos(a))
        pts.append((side * (x + f * u - w * v), y + f * v + w * u, WATER + 0.006))
    C.poly(name, pts if side > 0 else pts[::-1], PETAL if hash_(name) % 3 else PETAL_D, 0.004)
    return name


def hash_(s):
    return sum(ord(c) * (i + 3) for i, c in enumerate(s))


def petals():
    over, sense, places = [], set(), []
    n = 0
    for ring, (psi, count) in enumerate(RINGS):
        pts, turn = orbit(psi)
        sense.add(turn)
        m = len(pts)
        for k in range(count):
            i = round((k + 0.31 * ring) * m / count) % m
            x, y = pts[i]
            places.append((x, y))
            tail = [pts[(i - round(m * 0.075 * j / 10)) % m] for j in range(1, 11)]
            for side in (1, -1):
                C.tube(f"wake{n}", [(side * a, b, WATER + 0.002) for a, b in tail], 0.009, WAKE, [1 - 0.085 * j for j in range(10)])
                over += [f"wake{n}", petal(f"petal{n}", x, y, *flow(x, y), side)]
                n += 1
    assert len(sense) == 1, "one whirl at the right; its mirror picture at the left turns the other way"
    assert all(abs(flow(0, 0.1 * k)[0]) < 1e-12 for k in range(-8, 9)), "nothing flows across the line"
    for k in range(-7, 8):                                   # beside the line, at both sides, the flow goes the same way along it
        (u1, v1), (u2, v2) = flow(0.1, 0.1 * k), flow(-0.1, 0.1 * k)
        assert v1 < 0 and v2 < 0 and abs(v1 - v2) < 1e-12 and abs(u1 + u2) < 1e-12
    assert min(x for x, _ in places) - 0.045 > CLEAR, "the strip between the whirls is clear"
    return over, n


def court():
    for i in range(-9, 10):
        for j in range(-6, 8):
            x, y = 0.5 * i, 0.5 * j
            if abs(x) < HX + 0.1 and abs(y) < HY + 0.1:
                continue
            S.box(f"flag{i}_{j}", (x, y, -0.03), (0.49, 0.49, 0.05), SAND if (i + j) % 2 else SAND_L, bevel=0.006)
    S.box("under", (0, 1, -0.4), (12, 10, 0.2), SAND_D, bevel=0)
    S.box("water", (0, 0, WATER - 0.02), (2 * HX, 2 * HY, 0.04), POOL, bevel=0)
    for s in (-1, 1):
        S.box(f"kerb-x{s}", (s * (HX + 0.09), 0, -0.06), (0.18, 2 * HY + 0.36, 0.2), SAND_D, bevel=0.014)
        S.box(f"kerb-y{s}", (0, s * (HY + 0.09), -0.06), (2 * HX, 0.18, 0.2), SAND_D, bevel=0.014)
    wy = 3.1
    S.box("wall", (0, wy + 0.3, 1.4), (12, 0.1, 3.0), SHADE, bevel=0)
    for k in range(-3, 4):                                   # an arcade
        x = 1.25 * k
        S.box(f"pier{k}", (x + 0.625, wy, 0.75), (0.34, 0.4, 1.5), SAND, bevel=0.012)
        S.box(f"pier-cap{k}", (x + 0.625, wy, 1.53), (0.44, 0.48, 0.08), SAND_L, bevel=0.01)
        pts = [(x + 0.46 * math.cos(math.pi * i / 24), wy - 0.2, 1.57 + 0.46 * math.sin(math.pi * i / 24)) for i in range(25)]
        C.poly(f"arch{k}", pts + [(x - 0.625, wy - 0.2, 1.57), (x - 0.625, wy - 0.2, 2.7), (x + 0.625, wy - 0.2, 2.7), (x + 0.625, wy - 0.2, 1.57)], SAND, 0.02)
    for j, (x, y) in enumerate(((-1.95, 1.75), (1.95, 1.75), (-1.9, -0.6), (1.9, -0.6))):
        S.pot(f"pot{j}", x, y, 0, 0.2, 0.3)
        for k in range(12):
            a, b = 2 * math.pi * k / 12, 0.8 + 0.2 * math.cos(5 * k)
            p = lambda t, q: (x + 0.36 * t * math.cos(a), y + 0.36 * t * math.sin(a), 0.3 + q * b)
            C.tube(f"leaf{j}{k}", [p(0.1, 0), p(0.5, 0.3), p(1.0, 0.36), p(1.35, 0.24)], 0.024, GREEN if k % 2 else GREEN_D, [0.8, 1, 0.7, 0.15])


def world(name):
    bpy.context.view_layer.update()
    return bpy.data.objects[name].matrix_world.translation.copy()


def build():
    C.start(False)
    court()
    over, n = petals()
    # Tlatoāni behind the basin at the left, a green cloak with one seam, and a paper whose hole is its own mirror picture
    C.tla((-0.62, 1.28, 0), 1.2, facing=0, aim_r=(82, -4, 0), aim_l=(82, -4, 0), tail=58)
    body = bpy.data.objects["tla-body"]
    bpy.ops.mesh.primitive_cone_add(vertices=48, radius1=0.285, radius2=0.14, depth=0.56)
    o = S._finish(bpy.context.active_object, "tla-cloak", GREEN)
    o.parent, o.location, o.scale = body, (0, 0.0, 0.46), (1, 0.87, 1)
    for o in list(bpy.data.objects):
        if o.name.startswith(("tla-step", "tla-hem2")):
            bpy.data.objects.remove(o, do_unlink=True)
    S.capsule("tla-seam", (0, 0, 0), (0, 0, 0.01), 0.004, GREEN_D).parent = body
    a, b = world("tla-hand-1"), world("tla-hand1")
    mid = (a + b) / 2 + Vector((0, -0.05, 0.05))
    S.box("paper", mid, (0.46, 0.006, 0.3), PAPER, rot=(-18, 0, 0), bevel=0)
    tilt = math.radians(-18)
    q = lambda u, v: mid + Vector((u, -0.006 * math.cos(tilt) + v * -math.sin(tilt), v * math.cos(tilt)))
    leaf = [(0.085 * math.sin(math.pi * t) ** 0.8 * (1 + 0.16 * math.sin(6 * math.pi * t)), -0.115 + 0.23 * t) for t in [i / 24 for i in range(25)]]
    C.poly("paper-hole", [q(u, v) for u, v in leaf] + [q(-u, v) for u, v in leaf[-2:0:-1]], GREEN_D)
    S.capsule("paper-fold1", q(0, 0.118), q(0, 0.148), 0.002, SAND_D)
    S.capsule("paper-fold2", q(0, -0.148), q(0, -0.118), 0.002, SAND_D)
    # Mācron on the kerb at the right with the sieve
    C.mac((0.72, HY + 0.1, 0.045), 0.52, facing=-14, aim_r=(80, 6, 0), aim_l=(24, 20, 0), mood="happy")
    m = world("mac-hand_r")
    ring = m + Vector((-0.12, -0.05, 0.0))
    C.torus("sieve", ring, 0.095, 0.014, OAK)
    S.cyl("sieve-net", ring + Vector((0, 0, -0.012)), 0.09, 0.006, PAPER)
    S.capsule("sieve-handle", ring + (m - ring).normalized() * 0.095, m, 0.01, OAK)
    for k in range(7):
        r, t = 0.018 + 0.05 * ((k * 0.62) % 1), 2.4 * k
        S.sphere(f"sieve-petal{k}", ring + Vector((r * math.cos(t), r * math.sin(t), 0.004)), (0.02, 0.014, 0.008), PETAL if k % 2 else PETAL_D)
    for o in bpy.data.objects:
        if o.name.startswith(("petal", "wake", "leaf", "paper", "sieve", "arch", "pier")):
            o.display.show_shadows = False
    return over, n


if __name__ == "__main__":
    os.makedirs(C.OUT, exist_ok=True)
    over, n = build()
    C.SKY = SKY
    bpy.context.scene.display.light_direction = Vector((0.3, 0.25, 0.92)).normalized()
    C.shot(NAME, (0.0, -2.95, 2.6), (0.0, 0.42, 0.3), 35)
    few = [f"petal{k}" for k in range(n)]
    seen = {k: v["part_seen"] for k, v in exact.layers(C.OUT, NAME, few, over, bare=over).items()}
    print("petals", n, "least seen", min(seen.values()))
    assert n == 2 * sum(c for _, c in RINGS) and min(seen.values()) > 0.6
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump({"whirls": 2, "petals": n, "petalsOnEachSide": n // 2, "clearHalfWidthM": CLEAR, "leastSeen": min(seen.values()), "partSeen": {"petals": min(seen.values())}, "size_px": [S.W, S.H]}, f, indent=1)
    print("ok:blockout", NAME)
