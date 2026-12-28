"""Block-out for scene 1 of `ns-square-blowup`: the vine, and a round mirror in which it is a straight line that comes down to the floor.

    blender-python lean/art/tools/blockout_ns_square_blowup_scene_1.py OUT_DIR

The vine has the height u(t) = a / (1 - t). The mirror shows K / u(t) at the same t: a straight line. Asserted from the points themselves:
the line in the mirror is straight, falls evenly, and meets the floor at the foot of the pole, t = 1. The vine itself never reaches the pole.
"""
import json
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bpy  # noqa: E402
from mathutils import Vector  # noqa: E402
import blockout_classics as C  # noqa: E402
import courtyard as Y  # noqa: E402
import exact  # noqa: E402
import scene as S  # noqa: E402

NAME = "ns-square-blowup-scene-1"
S.W, S.H = 1200, 750
A, X0, SPAN, WALL_Y = 0.15, -1.72, 0.92, 1.1                 # height of the vine at t = 0; its place; way from t = 0 to t = 1; the wall
MIRROR, R = Vector((1.08, WALL_Y - 0.09, 1.5)), 0.62         # the mirror
FLOOR_M, X0_M, SPAN_M, HIGH_M = -0.3, -0.4, 0.68, 0.3      # in the mirror: its floor, place of t = 0, way to t = 1, height of the line at t = 0
BRICK, BRICK_D, MORTAR, FLAG, FLAG_D, GLASS, GLASS_D, FRAME, APRON, VINE, VINE_L = (0.85, 0.66, 0.54), (0.79, 0.59, 0.47), (0.88, 0.8, 0.71), (0.78, 0.75, 0.68), (0.72, 0.69, 0.62), (0.88, 0.94, 0.94), (0.76, 0.83, 0.82), (0.5, 0.36, 0.22), (0.5, 0.62, 0.42), (0.18, 0.42, 0.2), (0.33, 0.6, 0.28)


def corner():
    S.box("under", (0, 1, -0.06), (12, 8, 0.04), FLAG_D, bevel=0)
    for i in range(-7, 8):
        for j in range(-5, 3):
            S.box(f"flag{i}_{j}", (0.6 * i + 0.3 * (j % 2), 0.6 * j - 0.1, -0.02), (0.585, 0.585, 0.04), FLAG if (i + 2 * j) % 3 else FLAG_D, bevel=0.006)
    S.box("wall", (0, WALL_Y + 0.08, 1.5), (10, 0.1, 3.4), MORTAR, bevel=0)
    for j in range(17):
        for i in range(-9, 10):
            S.box(f"brick{i}_{j}", (0.42 * i + 0.21 * (j % 2), WALL_Y, 0.1 + 0.19 * j), (0.395, 0.1, 0.165), BRICK if (3 * i + j) % 4 else BRICK_D, bevel=0.008)


def vine():
    end = 0.962
    pts = [Vector((X0 + SPAN * t, 0.35, 0.03 + A / (1 - t))) for t in [end * i / 60 for i in range(61)]]
    C.tube("vine", pts, 0.028, VINE)
    over = ["vine"]
    for i in range(6, 60, 3):
        p, d = pts[i], (pts[i + 1] - pts[i - 1]).normalized()
        n = Vector((-d.z, 0, d.x))
        for e in (-1, 1):
            o = S.sphere(f"leaf{i}{e}", p + n * 0.055 * e + Vector((0, -0.02, 0)), (0.05, 0.012, 0.027), VINE_L)
            o.rotation_euler = (0, -math.atan2(n.z * e, n.x * e) + 0.4 * e, 0)
            over.append(o.name)
    pole = X0 + SPAN + 0.045
    S.cyl("pole", (pole, 0.35, 1.7), 0.03, 3.4, S.WOOD)
    assert pts[-1].x + 0.028 < pole - 0.03 + 0.045 and pts[-1].z > 2.9, "the vine leaves the picture and does not reach t = 1"
    S.pot("pot", X0, 0.35, 0, 0.16, 0.2)
    return over + ["pole"]


def mirror():
    c = MIRROR
    C.torus("m-frame", c, R + 0.02, 0.035, FRAME, rot=(90, 0, 0))
    o = S.cyl("m-glass", c, R + 0.01, 0.02, GLASS, verts=96)
    o.rotation_euler = (math.radians(90), 0, 0)
    half = math.sqrt(R * R - FLOOR_M ** 2)
    a0 = math.atan2(FLOOR_M, -half)
    a1 = math.atan2(FLOOR_M, half)
    low = [(c.x + R * math.cos(a), c.y - 0.013, c.z + R * math.sin(a)) for a in [(a0 + 2 * math.pi) + (a1 - a0) * i / 40 for i in range(41)]]
    C.poly("m-floor", low, GLASS_D)
    at = lambda x, z, y=-0.02: Vector((c.x + x, c.y + y, c.z + z))
    S.capsule("m-floorline", at(-half, FLOOR_M), at(half, FLOOR_M), 0.004, (0.5, 0.56, 0.55))
    u = lambda t: A / (1 - t)
    # the height in the mirror is HIGH_M * a / u(t); at t = 1 it is 0
    line = [(X0_M + SPAN_M * t, HIGH_M * A / u(t) if t < 1 else 0.0) for t in [i / 50 for i in range(51)]]
    slopes = [(b[1] - a[1]) / (b[0] - a[0]) for a, b in zip(line, line[1:])]
    assert max(slopes) - min(slopes) < 1e-9 and slopes[0] < 0, "a straight line that falls evenly"
    x1 = X0_M + SPAN_M
    top = math.sqrt(R * R - x1 * x1) - 0.03
    S.capsule("m-pole", at(x1, FLOOR_M), at(x1, top), 0.012, S.WOOD)
    leaves = []                                              # with leaves and a flat slope it is a vine, not a part of the letter N
    for i in range(3, 46, 6):
        for e in (-1, 1):
            o = S.sphere(f"m-leaf{i}{e}", at(line[i][0] + 0.012 * e, FLOOR_M + line[i][1] + 0.03 * e, -0.03), (0.028, 0.007, 0.015), VINE_L)
            o.rotation_euler = (0, math.radians(-50 if e > 0 else -40), 0)
            leaves.append(o.name)
    assert abs(line[-1][0] - x1) < 1e-12 and line[-1][1] == 0, "it meets the floor at the foot of the pole"
    assert all(math.hypot(x, z + FLOOR_M) < R - 0.03 for x, z in line)
    S.capsule("m-vine", at(line[0][0], FLOOR_M + line[0][1], -0.034), at(line[-1][0], FLOOR_M, -0.034), 0.014, VINE)
    return ["m-frame", "m-glass", "m-floor", "m-floorline", "m-pole", "m-vine"] + leaves


def build():
    C.start(False)
    corner()
    over = vine() + mirror()
    C.tla((-0.12, 0.25, 0), 0.8, facing=8, aim_r=(20, 10, 0), aim_l=(104, 40, 0), tail=-52)
    Y.tail_out(1, 1.3)
    C.mac((0.88, 0.2, 0), 0.56, facing=14, aim_r=(20, 16, 0), aim_l=(20, 16, 0), mood="curious")
    for o in bpy.data.objects:
        if o.name.startswith(("m-", "vine", "leaf", "pole", "brick")):
            o.display.show_shadows = False
    return over


if __name__ == "__main__":
    os.makedirs(C.OUT, exist_ok=True)
    over = build()
    bpy.context.scene.display.light_direction = Vector((-0.3, 0.2, 0.93)).normalized()
    C.shot(NAME, (-0.06, -3.9, 1.15), (-0.06, 0.3, 0.98), 38)
    seen = {k: v["part_seen"] for k, v in exact.layers(C.OUT, NAME, ["vine", "m-vine", "m-pole", "m-glass"], over, bare=over).items()}
    print(seen)
    assert min(seen["m-vine"], seen["vine"]) > 0.7
    gap = exact.apart(C.OUT, NAME)
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump({"vines": 1, "mirrors": 1, "poles": 1, "lineInTheMirror": "straight, meets the floor at the pole", "partSeen": seen, "gapToTheFriends_px": gap, "size_px": [S.W, S.H]}, f, indent=1)
    print("ok:blockout", NAME)
