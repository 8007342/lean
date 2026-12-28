"""Block-out for scene-1 of `lattice-polygons`: the descent for eight sides. Each frame comes from the next larger one as on the page.

The sides of a frame, as arrows from one point, end at the corners of the next frame. So the next frame has the same middle, its corners are at the distance of one old
side from it, and it is turned by half a step. The factor is 2 sin(180 / 8) = 0.765. The smallest side is as long as one gap of the net.

    blender-python lean/art/tools/blockout_lattice_polygons_scene_1.py OUT_DIR [--draft]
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

NAME, N, COUNT, GAP = "lattice-polygons-scene-1", 8, 6, 0.150
RED, CORD, STONE = (0.80, 0.22, 0.16), (0.98, 0.97, 0.92), (0.66, 0.63, 0.59)


def yard(ground=(0.87, 0.75, 0.55)):
    S.box("ground", (0, 1.0, -0.05), (30, 14, 0.1), ground, bevel=0)
    S.box("wall", (0, 2.9, 0.6), (30, 0.2, 1.2), (0.93, 0.84, 0.68), bevel=0)
    S.box("wall-foot", (0, 2.86, 0.09), (30, 0.2, 0.18), (0.80, 0.52, 0.36), bevel=0)


def corners():
    """The frames, the largest first: its corners, and then the arrows of its sides as the corners of the next."""
    f = 2 * math.sin(math.pi / N)
    r = GAP / f ** COUNT                                    # so that the last side is one gap
    frame, got = [Vector((r * math.cos(math.pi / N + 2 * math.pi * k / N), r * math.sin(math.pi / N + 2 * math.pi * k / N))) for k in range(N)], []
    for _ in range(COUNT):
        got.append(frame)
        frame = [frame[(k + 1) % N] - frame[k] for k in range(N)]
    side = [(p[1] - p[0]).length for p in got]
    assert all(abs(b / a - f) < 1e-5 for a, b in zip(side, side[1:])) and abs(side[-1] - GAP) < 1e-5
    assert all(abs((p[(k + 1) % N] - p[k]).length - s) < 1e-5 for p, s in zip(got, side) for k in range(N)), "eight equal sides"
    return got, side, f


def build():
    got, side, f = corners()
    C.start(False)
    yard((0.74, 0.71, 0.66))
    cx, cy, rods = 0.02, -0.02, []
    S.cyl("slab", (cx, cy, 0.01), 0.90, 0.05, (0.84, 0.80, 0.73), verts=96)
    for i, p in enumerate(got):
        t = 0.017 if i < 4 else 0.013
        for k in range(N):
            a, b = p[k], p[(k + 1) % N]
            S.capsule(f"rod{i}-{k}", (cx + a.x, cy + a.y, 0.037 + t), (cx + b.x, cy + b.y, 0.037 + t), t, RED)
            rods.append(f"rod{i}-{k}")
    net, x0, y0, nx, ny = [], -1.86, -0.62, 5, 8               # a part of the net, on the left
    for i in range(nx + 1):
        S.capsule(f"cord-x{i}", (x0 + GAP * i, y0, 0.012), (x0 + GAP * i, y0 + GAP * ny, 0.012), 0.008, CORD)
        net.append(f"cord-x{i}")
    for j in range(ny + 1):
        S.capsule(f"cord-y{j}", (x0, y0 + GAP * j, 0.014), (x0 + GAP * nx, y0 + GAP * j, 0.014), 0.008, CORD)
        net.append(f"cord-y{j}")
    C.mac((1.12, 0.02, 0), 0.60, facing=-62, aim_r=(30, 6, 0), aim_l=(16, 12, 0), mood="curious")
    bpy.data.objects["mac-body"].rotation_euler.x += math.radians(18)
    C.tla((0.62, 1.32, 0), 1.18, facing=-10, tail=68)
    Y.look_down(-6)
    every = rods + net
    return {"every": every, "over": every, "bare": every, "least": {n: 0.3 for n in every},
            "out": {"frames": COUNT, "sidesOfEach": N, "factor": round(f, 4), "lengthsInGaps": [round(s / GAP, 3) for s in side], "squaresOfTheSides": [round((s / GAP) ** 2, 2) for s in side]}}


if __name__ == "__main__":
    C.SKY = (0.72, 0.86, 0.94)
    hero.run(NAME, build, ((-0.15, -3.5, 3.1), (-0.15, 0.24, 0.32), 36), (-0.2, -0.3, 0.95), size=hero.SCENE)
