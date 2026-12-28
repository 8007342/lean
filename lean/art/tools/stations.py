"""The eight stations of `journey`: one picture for each chapter of the guided path. The programs blockout_journey_station_<n>.py call this one.

    import stations
    stations.run(n)
"""
import math
import os
import shutil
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

import postroom as R  # noqa: E402

GRASS, WOOD, WOOD_D, STONE, SANDY = (0.60, 0.72, 0.46), (0.66, 0.48, 0.31), (0.44, 0.31, 0.20), (0.74, 0.72, 0.68), (0.86, 0.78, 0.62)


def land(grass=GRASS, hills=True, tint=(0.56, 0.70, 0.50)):
    S.box("land", (0, 10, -0.1), (60, 40, 0.2), grass, bevel=0)
    if hills:
        for i, (x, r) in enumerate(((-9, 7), (2, 9), (13, 7))):
            S.sphere(f"hill{i}", (x, 25, -0.4), (r, 2, 3.2), tuple(c * (0.94 + 0.05 * i) for c in tint))


def bushes(spots, r=0.4):
    for i, (x, y) in enumerate(spots):
        S.sphere(f"bush{i}", (x, y, 0.28), (r, 0.8 * r, 0.9 * r), (C.GREEN, C.GREEN_D, (0.50, 0.68, 0.42))[i % 3])


def shoulder_bag(x, y, z, top):
    """A soft shoulder bag with a large rounded flap, a buckle and a long strap over a peg at the height `top`."""
    def plate(name, pts, y0, y1, c):
        o = Y.front(name, [(x + a, z + b) for a, b in pts], y0, y1, c)
        m = o.modifiers.new("round", "BEVEL")
        m.width, m.segments, m.limit_method = 0.010, 3, "ANGLE"
    low = [(0.17 * math.cos(t), 0.055 + 0.055 * math.sin(t)) for t in [math.pi + math.pi * i / 16 for i in range(17)]]
    plate("bag", low + [(0.145, 0.25), (-0.145, 0.25)], y - 0.05, y + 0.05, (0.74, 0.62, 0.42))
    tongue = [(0.155 * math.cos(t), 0.150 + 0.075 * math.sin(t)) for t in [math.pi + math.pi * i / 16 for i in range(17)]]
    plate("bag-flap", tongue + [(0.150, 0.262), (-0.150, 0.262)], y - 0.070, y - 0.045, (0.56, 0.38, 0.24))
    S.box("bag-buckle", (x, y - 0.076, z + 0.10), (0.036, 0.012, 0.045), (0.90, 0.74, 0.36), bevel=0.004)
    C.tube("bag-strap", [(x - 0.145, y, z + 0.22), (x - 0.10, y, z + 0.45), (x - 0.02, y, top + 0.005), (x + 0.02, y, top + 0.005), (x + 0.10, y, z + 0.45), (x + 0.145, y, z + 0.22)], 0.014, (0.56, 0.38, 0.24))
    return ["bag", "bag-flap", "bag-buckle", "bag-strap"]


def one():
    """Dusk outside the gate: stepping stones, the first of them glowing, and the satchel on the gatepost."""
    C.SKY = (0.62, 0.55, 0.70)
    land((0.36, 0.46, 0.42), True, (0.38, 0.42, 0.50))
    for s, a, b in ((-1, -8.0, -1.72), (1, -0.38, 8.0)):
        S.box(f"hedge{s}", ((a + b) / 2, 1.6, 0.5), (b - a, 0.45, 1.0), (0.20, 0.34, 0.28), bevel=0.09)
    for x in (-1.60, -0.50):
        S.box(f"post{x}", (x, 1.55, 0.9), (0.16, 0.16, 1.8), WOOD, bevel=0.02)
        S.sphere(f"ball{x}", (x, 1.55, 1.87), (0.1,) * 3, WOOD)
    for i in range(6):                                      # the closed leaf of the gate
        S.box(f"leaf{i}", (-1.42 + 0.148 * i, 1.56, 0.66), (0.055, 0.035, 1.12), (0.20, 0.40, 0.32), bevel=0.01)
    for z in (0.34, 0.98):
        S.box(f"bar{z}", (-1.05, 1.58, z), (0.96, 0.04, 0.08), (0.20, 0.40, 0.32), bevel=0.01)
    S.capsule("peg", (-0.50, 1.46, 1.38), (-0.50, 1.36, 1.40), 0.014, WOOD_D)
    bag = shoulder_bag(-0.50, 1.38, 0.66, 1.41)
    way, names = [(-1.02, 0.98), (-0.86, 0.48), (-0.56, 0.02), (-0.14, -0.40), (0.38, -0.76), (0.98, -1.06), (1.66, -1.30)], []
    for i, (x, y) in enumerate(way):
        S.cyl(f"step{i}", (x, y, 0.025), 0.21, 0.06, (1.0, 0.80, 0.36) if i == 0 else (0.60, 0.60, 0.66), verts=40)
        names.append(f"step{i}")
    assert all(b[1] < a[1] for a, b in zip(way, way[1:])), "the path leads away from the gate"
    C.torus("halo", (*way[0], 0.030), 0.222, 0.016, (1.0, 0.90, 0.60))
    C.tla((0.45, 0.42, 0), 1.15, facing=-10, aim_r=(40, 30, 0), tail=66)
    Y.look_down(-6)
    m = (1.42, -0.22)                                       # on the other side of the path, clear of every stone
    assert min(math.dist(m, p) for p in way) > 0.21 + 0.25
    C.mac((*m, 0), 0.52, facing=-24, aim_r=(20, 14, 0), aim_l=(20, 14, 0))
    every = names + ["halo"] + bag
    return every, {"halo": 0.4, "bag": 0.2, "bag-strap": 0.5}, {"steps": len(way), "glowing": 1, "satchels": 1}, ((0.1, -4.4, 2.0), (0.1, 0.2, 0.72), 36), (-0.5, -0.4, 0.8)


def on_wall(corner, d, u, z, out):
    n = Vector((d.y, -d.x, 0)) if d.x > 0 else Vector((-d.y, d.x, 0))
    return corner + d * u + n * out + Vector((0, 0, z))


def two():
    """The old workshop: set squares on the left wall, clock faces without digits on the right wall."""
    C.SKY = (0.95, 0.90, 0.76)
    corner = Vector((0.0, 2.1, 0))
    left, right = Vector((-0.86, -0.51, 0)), Vector((0.86, -0.51, 0))
    S.box("floor", (0, 0, -0.05), (12, 12, 0.1), (0.62, 0.45, 0.30), bevel=0)
    for n, d, c in (("wall-left", left, (0.86, 0.76, 0.58)), ("wall-right", right, (0.80, 0.70, 0.53))):
        a, b = corner, corner + d * 5
        Y.mesh(n, [tuple(a), tuple(b), tuple(b + Vector((0, 0, 3.4))), tuple(a + Vector((0, 0, 3.4)))], [(0, 1, 2, 3)], c)
    squares, clocks = [], []
    for i, (u, z, w, h) in enumerate(((0.75, 1.55, 0.62, 0.62), (0.72, 0.92, 0.50, 0.36), (1.62, 1.72, 0.44, 0.72), (1.58, 1.08, 0.56, 0.40), (2.14, 1.10, 0.36, 0.52))):
        P = lambda a, b, o: tuple(on_wall(corner, left, u + a, z + b, o))
        A, B = [(0, 0), (w, 0), (0, h)], [(0.09, 0.09), (0.09 + 0.40 * w, 0.09), (0.09, 0.09 + 0.40 * h)]
        v = [P(a, b, o) for o in (0.05, 0.01) for a, b in A + B]
        f = [(0, 1, 4, 3), (1, 2, 5, 4), (2, 0, 3, 5)]
        f += [(6, 9, 10, 7), (7, 10, 11, 8), (8, 11, 9, 6)] + [(0, 6, 7, 1), (1, 7, 8, 2), (2, 8, 6, 0)] + [(3, 4, 10, 9), (4, 5, 11, 10), (5, 3, 9, 11)]
        Y.mesh(f"square{i}", v, f, ((0.86, 0.64, 0.28), (0.60, 0.40, 0.24), (0.50, 0.56, 0.58))[i % 3])
        squares.append(f"square{i}")
    for i, (u, z, r, h, m) in enumerate(((0.92, 1.72, 0.30, 300, 60), (0.86, 1.02, 0.22, 200, 330), (1.78, 1.58, 0.36, 40, 140), (2.46, 1.74, 0.24, 330, 20))):
        q = on_wall(corner, right, u, z, 0.03)
        turn = math.degrees(math.atan2(right.y, right.x))
        for n, rr, dd, c, off in (("rim", r, 0.05, (0.84, 0.64, 0.28), 0.0), ("face", 0.86 * r, 0.052, (0.98, 0.96, 0.88), 0.004)):
            nrm = on_wall(corner, right, 0, 0, 1) - corner
            o = S.cyl(f"clock-{n}{i}", q + nrm * off, rr, dd, c)
            o.rotation_euler = (math.radians(90), 0, math.radians(turn))
        for n, a, ln in (("hour", h, 0.48), ("minute", m, 0.72)):
            t = math.radians(a)
            p0, p1 = on_wall(corner, right, u, z, 0.068), on_wall(corner, right, u + ln * r * math.sin(t), z + ln * r * math.cos(t), 0.068)
            S.capsule(f"{n}{i}", p0, p1, 0.011 if n == "minute" else 0.015, (0.22, 0.18, 0.18))
            clocks.append(f"{n}{i}")
        clocks += [f"clock-rim{i}", f"clock-face{i}"]
    h = R.desk("bench", 0.0, 0.45, 1.9, 0.62, 0.66, WOOD)
    S.box("plank0", (0.38, 0.45, h + 0.03), (0.7, 0.16, 0.05), (0.82, 0.64, 0.42), rot=(0, 0, 8), bevel=0.006)
    S.box("plank1", (0.46, 0.42, h + 0.08), (0.5, 0.13, 0.05), (0.76, 0.58, 0.38), rot=(0, 0, -6), bevel=0.006)
    C.mac((-0.42, 0.45, h), 0.52, facing=10, aim_r=(20, 14, 0), aim_l=(100, 20, 0))
    C.tla((1.36, -0.05, 0), 0.98, facing=-16, tail=-66)
    every = squares + clocks
    return every, {n: 0.2 if "rim" in n else 0.35 for n in every}, {"setSquares": 5, "clocks": 4, "digits": 0}, ((0.0, -4.1, 1.8), (0.0, 0.8, 1.03), 34), (-0.4, -0.6, 0.7)


def three():
    """The greenhouse from the garden: its door is open, and one sees benches with pots, trays and crates, and the courtyard beyond."""
    C.SKY = (0.80, 0.91, 0.95)
    land()
    white, y0, y1 = (0.95, 0.95, 0.91), 0.9, 3.2
    S.box("paving", (0, 6.0, 0.012), (14, 10, 0.03), (0.82, 0.76, 0.66), bevel=0)
    S.box("court-wall", (0, 7.6, 0.8), (14, 0.2, 1.6), (0.93, 0.85, 0.70), bevel=0.02)
    S.box("house-floor", (0, (y0 + y1) / 2, 0.02), (4.2, y1 - y0, 0.04), (0.74, 0.62, 0.50), bevel=0)
    for y in (y0, y1):
        for x in (-2.1, -1.3, -0.5, 0.5, 1.3, 2.1):
            S.box(f"post{x}{y}", (x, y, 0.98), (0.07, 0.07, 1.96), white, bevel=0.006)
        for x in (-1.3, 1.3):
            S.box(f"sill{x}{y}", (x, y, 0.22), (1.66, 0.09, 0.44), (0.86, 0.72, 0.56), bevel=0.008)
        S.box(f"beam{y}", (0, y, 1.98), (4.3, 0.09, 0.09), white, bevel=0.008)
        for s in (-1, 1):
            S.capsule(f"gable{s}{y}", (s * 2.12, y, 1.98), (0, y, 2.78), 0.04, white)
            S.capsule(f"gable-in{s}{y}", (s * 0.9, y, 1.98), (s * 0.9, y, 2.42), 0.026, white)
    for s in (-1, 1):
        S.capsule(f"eave{s}", (s * 2.12, y0, 1.98), (s * 2.12, y1, 1.98), 0.035, white)
        for t in (0.0, 0.5, 1.0):
            S.capsule(f"rafter{s}{t}", (s * 2.12, y0 + t * (y1 - y0), 1.98), (0, y0 + t * (y1 - y0), 2.78), 0.022, white)
    S.capsule("ridge", (0, y0, 2.78), (0, y1, 2.78), 0.04, white)
    ang = math.radians(-66)                                # the door stands open to us
    u = Vector((math.cos(ang), math.sin(ang), 0))
    hinge = Vector((0.5, y0 - 0.04, 0))
    for k, a in ((0, 0.04), (1, 0.90)):
        p = hinge + u * a
        S.box(f"door{k}", (p.x, p.y, 0.96), (0.07, 0.05, 1.86), (0.24, 0.52, 0.46), rot=(0, 0, math.degrees(ang)), bevel=0.006)
    for z in (0.08, 0.92, 1.84):
        p = hinge + u * 0.47
        S.box(f"door-bar{z}", (p.x, p.y, z), (0.90, 0.05, 0.10), (0.24, 0.52, 0.46), rot=(0, 0, math.degrees(ang)), bevel=0.006)
    things = []
    for s in (-1, 1):                                       # a bench on each side
        S.box(f"bench{s}", (s * 1.3, 2.1, 0.70), (1.4, 0.8, 0.06), WOOD, bevel=0.01)
        for a in (-0.6, 0.6):
            S.box(f"bench-leg{s}{a}", (s * 1.3 + a, 1.76, 0.34), (0.07, 0.07, 0.68), WOOD_D, bevel=0.006)
    for i, x in enumerate((-1.82, -1.44, -1.00)):
        S.pot(f"pot{i}", x, 1.95, 0.73, 0.12, 0.17)
        for j in range(7):
            a = 2 * math.pi * j / 7
            C.tube(f"pl{i}{j}", [(x, 1.95, 0.88), (x + 0.10 * math.cos(a), 1.95 + 0.10 * math.sin(a), 1.04), (x + 0.20 * math.cos(a), 1.95 + 0.20 * math.sin(a), 1.02)], 0.026, C.GREEN if j % 2 else C.GREEN_D, [0.6, 1, 0.2])
    S.box("tray", (1.02, 1.95, 0.76), (0.56, 0.34, 0.06), (0.52, 0.36, 0.24), bevel=0.006)
    for i in range(7):
        S.sphere(f"sprout{i}", (0.82 + 0.066 * i, 1.90 + 0.09 * (i % 2), 0.83), (0.028, 0.028, 0.045), C.GREEN)
    for i, (x, z) in enumerate(((1.62, 0.84), (1.90, 0.84), (1.74, 1.05))):
        S.box(f"crate{i}", (x, 2.0, z), (0.26, 0.26, 0.20), (0.80, 0.62, 0.40) if i % 2 else (0.72, 0.54, 0.34), rot=(0, 0, 5 * i), bevel=0.008)
    Y.prism("way", [(-0.5, -4.5), (0.6, -4.5), (0.42, 0.9), (-0.42, 0.9)], 0.0, 0.014, SANDY, bevel=0)
    bushes([(-2.9, 0.9), (-2.6, 0.2), (2.9, 0.8), (3.3, 0.1)], 0.42)
    C.tla((-1.45, -1.15, 0), 0.92, facing=16, tail=-66)
    C.mac((0.10, 0.40, 0.02), 0.54, facing=0, aim_r=(20, 14, 0), aim_l=(112, 40, 0))
    return ["door0", "door1"], {}, {"doors": 1, "door": "open"}, ((0.0, -5.4, 1.85), (0.0, 1.0, 1.12), 36), (-0.5, -0.5, 0.75)


def four():
    """The foot of the hill: the first stone steps, the sieve shed beside them, and the round floor above. The hill leaves the picture at the top."""
    C.SKY = (0.80, 0.90, 0.95)
    S.box("land", (0, -4, -0.1), (40, 10, 0.2), GRASS, bevel=0)
    slope = 0.78
    up = lambda x, y, d=0.0: (x, y, slope * (y - 0.8) + d)
    Y.mesh("hill", [(-20, 0.8, 0), (20, 0.8, 0), up(20, 26), up(-20, 26)], [(0, 1, 2, 3)], (0.56, 0.69, 0.42))
    for i in range(9):
        y = 0.62 + 0.25 * i
        S.box(f"stair{i}", (0.25 + 0.02 * i, y, slope * max(0, y - 0.8) + 0.03), (0.92, 0.30, 0.20), (0.82, 0.80, 0.75) if i % 2 else (0.75, 0.73, 0.69), bevel=0.02)
    fx, fy, lean = 0.55, 4.1, math.atan(slope)              # the round floor lies in the slope, and grass grows over its lower edge
    o = S.cyl("round-floor", up(fx, fy, 0.0), 1.30, 0.08, (0.80, 0.76, 0.68), verts=72)
    o.rotation_euler = (lean, 0, 0)
    C.torus("round-rim", up(fx, fy, 0.03), 1.27, 0.045, (0.68, 0.64, 0.58), rot=(math.degrees(lean), 0, 0))
    for i in range(44):
        a = math.radians(200 + 140 * i / 43)
        x, y = fx + 1.33 * math.cos(a), fy + 1.33 * math.sin(a) * math.cos(lean)
        h = 0.20 + 0.07 * math.sin(5 * i)
        S.capsule(f"blade{i}", up(x, y, -0.04), up(x + 0.05 * math.sin(3 * i), y, h), 0.030, (0.45, 0.60, 0.34) if i % 2 else (0.50, 0.65, 0.37))
    x, y = -1.85, 0.55                                      # the sieve shed
    S.box("shed", (x, y + 0.35, 0.62), (1.30, 0.8, 1.24), (0.68, 0.48, 0.31), bevel=0.01)
    for i in range(6):
        S.box(f"shed-gap{i}", (x - 0.54 + 0.216 * i, y - 0.053, 0.62), (0.012, 0.008, 1.2), (0.50, 0.34, 0.22), bevel=0)
    Y.front("shed-roof", [(x - 0.80, 1.20), (x + 0.80, 1.20), (x, 1.78)], y - 0.22, y + 0.85, (0.58, 0.32, 0.25))
    for i, (dx, dz, r) in enumerate(((-0.36, 0.78, 0.20), (0.12, 0.86, 0.15), (0.44, 0.56, 0.17))):
        o = S.cyl(f"sieve-net{i}", (x + dx, y - 0.075, dz), r * 0.94, 0.012, (0.92, 0.86, 0.70))
        o.rotation_euler = (math.radians(90), 0, 0)
        C.torus(f"sieve{i}", (x + dx, y - 0.09, dz), r, 0.022, (0.84, 0.64, 0.34), rot=(90, 0, 0))
    Y.prism("way", [(-0.4, -5), (0.9, -5), (0.70, 0.5), (-0.20, 0.5)], 0.0, 0.014, SANDY, bevel=0)
    bushes([(2.1, 0.9), (2.7, 0.5), (-3.2, 0.7)], 0.40)
    C.tla((1.32, -0.20, 0), 1.10, facing=-14, tail=66)
    C.mac((0.25, 0.58, 0.13), 0.52, facing=4, aim_r=(20, 14, 0), aim_l=(120, 20, 0))
    return ["stair0"], {"stair0": 0.3}, {"visibleTop": False}, ((0.0, -4.8, 1.8), (0.0, 0.8, 1.32), 34), (-0.5, -0.5, 0.75)


def five():
    """The far end of the garden at blue hour: the tall wall and the lamp pole both leave the picture at the top."""
    C.SKY = (0.36, 0.44, 0.66)
    S.box("land", (0, 5, -0.1), (40, 30, 0.2), (0.32, 0.44, 0.46), bevel=0)
    S.box("tall-wall", (-1.2, 2.2, 5), (4.6, 0.3, 10), (0.50, 0.50, 0.62), bevel=0)
    for r in range(24):
        for c in range(9):
            x = -3.25 + 0.54 * c + 0.27 * (r % 2)
            if x < 0.98 and (3 * r + 5 * c) % 4 == 0:
                S.box(f"brick{r}{c}", (x, 2.045, 0.14 + 0.25 * r), (0.48, 0.02, 0.20), (0.55, 0.55, 0.67) if c % 2 else (0.46, 0.46, 0.58), bevel=0.01)
    for i in range(5):                                      # some ivy at the foot
        for j in range(5 + i % 3):
            S.sphere(f"ivy{i}{j}", (-3.0 + 0.8 * i + 0.1 * math.sin(3 * j), 2.0, 0.12 + 0.17 * j), (0.12, 0.03, 0.08), (0.22, 0.42, 0.36) if j % 2 else (0.18, 0.34, 0.32))
    px, py = 1.95, 1.2
    S.capsule("pole", (px, py, 0), (px, py, 9), 0.055, (0.24, 0.24, 0.34))
    S.cyl("pole-foot", (px, py, 0.06), 0.16, 0.12, (0.24, 0.24, 0.34))
    lamps = []
    for i, z in enumerate((0.95, 1.50, 2.12, 2.82)):
        s = 1 if i % 2 else -1
        S.capsule(f"arm{i}", (px, py, z), (px + s * 0.26, py, z + 0.05), 0.016, (0.24, 0.24, 0.34))
        S.sphere(f"lamp{i}", (px + s * 0.30, py, z - 0.02), (0.085,) * 3, (1.0, 0.84, 0.46))
        lamps.append(f"lamp{i}")
    Y.prism("way", [(-0.2, -5), (1.3, -5), (1.35, 2.0), (1.12, 2.0)], 0.0, 0.014, (0.56, 0.56, 0.62), bevel=0)
    C.tla((-0.70, -0.10, 0), 1.15, facing=14, tail=-66)
    Y.look_down(-8)
    C.mac((0.85, -0.25, 0.01), 0.54, facing=-8, aim_r=(20, 14, 0), aim_l=(118, 26, 0))
    rest = ["pole-foot"] + [f"arm{i}" for i in range(4)]
    return ["pole"] + lamps + rest, {"pole": 0.2, **{n: 0.0 for n in lamps + rest}}, {"poles": 1, "walls": 1}, ((0.0, -4.6, 1.5), (0.0, 0.6, 1.12), 34), (0.4, -0.6, 0.7)


def six():
    """The quiet grounds: the raked sand in front, and the still lake behind."""
    C.SKY = (0.93, 0.90, 0.84)
    land((0.62, 0.72, 0.50), True, (0.60, 0.70, 0.62))
    S.box("lake", (0, 9.2, 0.012), (30, 11.5, 0.02), (0.66, 0.82, 0.88), bevel=0)
    S.box("sand", (0, -0.35, 0.02), (5.6, 3.1, 0.05), (0.93, 0.86, 0.70), bevel=0.01)
    for n, (x, y, a, b) in enumerate(((0, 1.24, 5.8, 0.10), (0, -1.94, 5.8, 0.10), (-2.85, -0.35, 0.10, 3.28), (2.85, -0.35, 0.10, 3.28))):
        S.box(f"edge{n}", (x, y, 0.05), (a, b, 0.12), WOOD_D, bevel=0.01)
    lines = []
    for i in range(19):                                     # the lines of the rake are straight and equally far apart
        y = -1.80 + 0.16 * i
        S.capsule(f"line{i}", (-2.74, y, 0.044), (2.74, y, 0.044), 0.014, (0.84, 0.75, 0.58))
        lines.append(f"line{i}")
    for i, x in enumerate((-3.6, -3.3, 3.5, 3.9)):
        for j in range(5):
            C.tube(f"reed{i}{j}", [(x + 0.06 * j, 3.3, 0), (x + 0.06 * j, 3.3, 0.45), (x + 0.10 * j, 3.3, 0.85)], 0.014, C.GREEN_D, [1, 0.8, 0.3])
    C.tla((-1.05, 1.95, 0), 1.15, facing=14, tail=-66)
    C.mac((1.30, 1.75, 0), 0.54, facing=-14, aim_r=(74, 10, 0), aim_l=(20, 14, 0))
    h = Y.world("mac-hand_r")
    a, b = Vector((h.x - 0.07, h.y - 0.02, h.z + 0.30)), Vector((h.x - 0.20, 1.10, 0.10))
    S.capsule("rake", a, b, 0.013, WOOD)
    S.box("rake-head", b, (0.34, 0.03, 0.03), WOOD_D, bevel=0.004)
    return lines, {n: 0.4 if i > 1 else 0.0 for i, n in enumerate(lines)}, {"rakedLines": len(lines), "wavesOnTheLake": 0}, ((0.0, -4.9, 2.25), (0.0, 0.8, 0.62), 36), (-0.5, -0.4, 0.8)


def seven():
    """The water workshop: its door, the calm stream in front of it, and the terrace on the roof."""
    C.SKY = (0.80, 0.90, 0.94)
    land()
    wall, y = (0.90, 0.88, 0.80), 1.7
    S.box("house", (-0.3, y + 1.0, 0.95), (4.2, 2.0, 1.9), wall, bevel=0.02)
    S.box("roof", (-0.3, y + 0.95, 1.95), (4.5, 2.3, 0.12), (0.52, 0.44, 0.40), bevel=0.02)
    for i in range(10):
        S.box(f"rail{i}", (-2.42 + 0.47 * i, y - 0.08, 2.22), (0.045, 0.045, 0.46), WOOD, bevel=0.005)
    S.box("rail-top", (-0.3, y - 0.08, 2.46), (4.35, 0.07, 0.05), WOOD, bevel=0.008)
    for i, x in enumerate((-1.9, 0.5, 1.4)):
        S.pot(f"roofpot{i}", x, y + 0.4, 2.0, 0.17, 0.26)
        S.sphere(f"roofbush{i}", (x, y + 0.4, 2.52), (0.27, 0.2, 0.28), C.GREEN if i % 2 else C.GREEN_D)
    S.box("door-frame", (-0.45, y - 0.02, 0.72), (0.86, 0.08, 1.44), WOOD_D, bevel=0.01)
    S.box("door", (-0.45, y - 0.06, 0.70), (0.72, 0.05, 1.36), (0.20, 0.46, 0.56), bevel=0.012)
    S.sphere("door-knob", (-0.19, y - 0.11, 0.68), (0.03,) * 3, R.BRASS)
    for x in (-1.6, 0.95):
        S.box(f"win-frame{x}", (x, y - 0.01, 1.06), (0.72, 0.06, 0.62), WOOD_D, bevel=0.01)
        S.box(f"win{x}", (x, y - 0.035, 1.06), (0.60, 0.04, 0.50), (0.74, 0.86, 0.90), bevel=0)
    n, bank, mid = 60, [], lambda x: 0.35 + 0.16 * math.sin(0.9 * x)
    for name, w, z, c in (("bank", 0.52, 0.006, (0.76, 0.70, 0.58)), ("stream", 0.42, 0.014, (0.55, 0.78, 0.86))):
        v = [p for i in range(n + 1) for x in [-9 + 18 * i / n] for p in ((x, mid(x) - w, z), (x, mid(x) + w, z))]
        Y.mesh(name, v, [(2 * i, 2 * i + 2, 2 * i + 3, 2 * i + 1) for i in range(n)], c)
    S.box("bridge", (-0.45, mid(-0.45), 0.09), (0.72, 1.24, 0.07), WOOD, bevel=0.01)
    bushes([(-3.0, 1.4), (2.3, 1.7), (2.9, 1.4)], 0.42)
    C.tla((0.92, -0.72, 0), 1.10, facing=-12, tail=66)
    C.mac((-0.45, mid(-0.45), 0.125), 0.52, facing=6, aim_r=(20, 14, 0), aim_l=(112, 30, 0))
    return ["stream"], {"stream": 0.3}, {"streams": 1, "water": "calm"}, ((0.0, -4.9, 1.95), (0.0, 0.8, 1.10), 35), (-0.5, -0.5, 0.75)


def eight():
    """The lit window of the post room in the evening, seen from the garden."""
    C.SKY = (0.20, 0.24, 0.42)
    S.box("land", (0, 0, -0.1), (40, 20, 0.2), (0.24, 0.34, 0.36), bevel=0)
    y, x0, x1, z0, z1 = 1.0, -1.05, 1.05, 0.86, 2.12        # the wall with a real opening
    wall = (0.40, 0.38, 0.48)
    for n, a, b, c, d in (("w-left", -8, x0, 0, 5), ("w-right", x1, 8, 0, 5), ("w-low", x0, x1, 0, z0), ("w-high", x0, x1, z1, 5)):
        S.box(n, ((a + b) / 2, y + 0.1, (c + d) / 2), (b - a, 0.2, d - c), wall, bevel=0)
    S.box("inside", (0, 2.62, 1.6), (6, 0.04, 3.6), (1.0, 0.86, 0.52), bevel=0)
    S.box("inside-floor", (0, 1.9, 0.7), (6, 1.4, 0.04), (0.70, 0.50, 0.30), bevel=0)
    back = R.BACK
    R.BACK = 2.58
    R.holes(-1.35, 1.02, 10, 6)
    R.BACK = back
    frame = (0.62, 0.44, 0.28)
    for n, p, s in (("f-l", (x0, y - 0.02, (z0 + z1) / 2), (0.09, 0.12, z1 - z0 + 0.09)), ("f-r", (x1, y - 0.02, (z0 + z1) / 2), (0.09, 0.12, z1 - z0 + 0.09)), ("f-t", (0, y - 0.02, z1), (x1 - x0, 0.12, 0.09)), ("f-m", (0, y + 0.02, (z0 + z1) / 2), (0.05, 0.05, z1 - z0))):
        S.box(n, p, s, frame, bevel=0.01)
    S.box("sill", (0, y - 0.10, z0 - 0.02), (2.36, 0.36, 0.07), frame, bevel=0.01)
    a0, a1, yf, beads = 0.22, 0.76, y - 0.14, []            # the bead frame on the sill
    for n, p, s in (("bf0", (a0, yf, z0 + 0.19), (0.03, 0.06, 0.36)), ("bf1", (a1, yf, z0 + 0.19), (0.03, 0.06, 0.36)), ("bf2", ((a0 + a1) / 2, yf, z0 + 0.03), (a1 - a0, 0.06, 0.03)), ("bf3", ((a0 + a1) / 2, yf, z0 + 0.36), (a1 - a0, 0.06, 0.03))):
        S.box(n, p, s, WOOD_D, bevel=0.005)
        beads.append(n)
    for r, left in enumerate((3, 5, 2)):
        z = z0 + 0.10 + 0.095 * r
        S.capsule(f"bwire{r}", (a0, yf, z), (a1, yf, z), 0.005, (0.40, 0.36, 0.34))
        beads.append(f"bwire{r}")
        for i in range(6):
            x = a0 + 0.055 + 0.062 * i if i < left else a1 - 0.055 - 0.062 * (5 - i)
            S.sphere(f"bead{r}{i}", (x, yf, z), (0.029,) * 3, (0.80, 0.34, 0.22) if r % 2 else (0.24, 0.56, 0.54))
            beads.append(f"bead{r}{i}")
    bushes([(-2.2, 0.6), (-1.6, 0.55), (1.7, 0.6), (2.3, 0.5)], 0.36)
    for i in range(4):
        bpy.data.objects[f"bush{i}"].data.materials[0] = S.mat((0.18, 0.34, 0.30) if i % 2 else (0.22, 0.40, 0.33))
    rnd = __import__("random").Random(3)
    C.tla((-0.72, -0.20, 0), 1.05, facing=14, tail=-66)
    C.mac((0.98, -0.25, 0), 0.52, facing=-14, aim_r=(20, 14, 0), aim_l=(20, 14, 0))
    return beads, {f"bwire{r}": 0.1 for r in range(3)}, {"beadFrames": 1, "beads": 18}, ((0.0, -4.3, 1.55), (0.0, 0.7, 1.03), 35), (-0.3, -0.7, 0.6)


def run(n):
    make = (one, two, three, four, five, six, seven, eight)[n - 1]
    C.start(False)
    every, least, out, cam, light = make()
    bare = every if n in (2, 5, 6, 8) else []               # in the others the painter sees these things and keeps them
    hero.run(f"journey-station-{n}", lambda: {"every": every, "bare": bare, "least": least, "out": out}, cam, light)
    if not bare:
        shutil.copy(os.path.join(C.OUT, f"journey-station-{n}.png"), os.path.join(C.OUT, f"journey-station-{n}-bare.png"))
