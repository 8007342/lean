"""Block-out for scene-1 of `polya-vinogradov`: seven arrows of one length, each turned by a seventh of a full turn: a closed ring.

The program walks along the arrows and checks that the walk ends where it began: the seven steps add up to nothing.

    blender-python lean/art/tools/blockout_polya_vinogradov_scene_1.py OUT_DIR [--draft]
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

NAME, N, STEP, W = "polya-vinogradov-scene-1", 7, 0.52, 0.030
EARTH, TEAL, ROPE = (0.90, 0.82, 0.64), (0.10, 0.50, 0.49), (0.72, 0.54, 0.32)


def walk():
    p, pts = Vector((0, 0)), []
    for k in range(N):
        a = 2 * math.pi * k / N
        pts.append(p.copy())
        p = p + STEP * Vector((math.cos(a), math.sin(a)))
    assert p.length < 1e-6, "the seven steps add up to nothing"
    middle = sum(pts, Vector((0, 0))) / N
    pts = [q - middle for q in pts]
    r = STEP / (2 * math.sin(math.pi / N))
    assert all(abs(q.length - r) < 1e-6 for q in pts)
    return pts, r


def build():
    pts, r = walk()
    C.start(False)
    S.box("terrace", (0, 6, -0.1), (40, 24, 0.2), (0.62, 0.74, 0.46), bevel=0)
    S.cyl("floor", (0, 0.10, 0.004), 1.95, 0.012, EARTH, verts=96)
    C.torus("rope", (0, 0.10, 0.03), 1.95, 0.035, ROPE)
    for i in range(72):                                     # the twist of the rope
        a = 2 * math.pi * i / 72
        S.sphere(f"twist{i}", (1.95 * math.cos(a), 0.10 + 1.95 * math.sin(a), 0.045), (0.034, 0.034, 0.030), (0.82, 0.65, 0.42))
    arrows = []
    for k in range(N):
        a, b = pts[k], pts[(k + 1) % N]
        d = (b - a).normalized()
        n = Vector((-d.y, d.x))
        h = b - d * 0.13
        assert abs((b - a).length - STEP) < 1e-6
        out = [a + n * W * 0.5, a - n * W * 0.5, h - n * W * 0.5, h - n * 0.062, b, h + n * 0.062, h + n * W * 0.5]
        Y.prism(f"arrow{k}", [tuple(q) for q in out], 0.012, 0.040, TEAL, bevel=0.003)
        arrows.append(f"arrow{k}")
    s = pts[0]
    S.sphere("ball", (s.x, s.y, 0.075), (0.052,) * 3, (0.95, 0.50, 0.18))                  # the start, and the end
    C.tla((0.05, r + 0.42, 0), 1.10, facing=0, tail=72)
    F.ring("scarf", bpy.data.objects["tla-body"], (0, -0.01, 0.71), 0.125, 0.036, (0.92, 0.62, 0.30))
    bpy.data.objects["tla-body"].rotation_euler.x += math.radians(12)
    Y.look_down(-6)
    c = Vector((0, -0.02, 0.10))                             # the dial over the middle of the ring, on a long handle
    print("hands left", Y.reach(-1, (-0.05, r + 0.10, 0.50)), Y.reach(1, (0.12, r + 0.12, 0.56)))
    S.capsule("dial-handle", c + Vector((0, 0.15, 0.0)), Y.world("tla-hand-1") + Vector((0.01, 0.0, 0)), 0.013, (0.55, 0.38, 0.24))
    ring = lambda r: [(c.x + r * math.cos(2 * math.pi * (k + 0.5) / N), c.y + r * math.sin(2 * math.pi * (k + 0.5) / N)) for k in range(N)]
    Y.prism("dial", ring(0.175), c.z - 0.012, c.z + 0.010, (0.62, 0.44, 0.28))              # a board with seven sides: it must not look like a clock
    Y.prism("dial-face", ring(0.155), c.z + 0.010, c.z + 0.014, (0.97, 0.94, 0.86), bevel=0)
    marks = []
    for k in range(N):                                      # one line for each direction; the arrow shows one of them
        u = Vector((math.cos(2 * math.pi * k / N), math.sin(2 * math.pi * k / N), 0))
        S.capsule(f"mark{k}", c + 0.02 * u + Vector((0, 0, 0.016)), c + 0.135 * u + Vector((0, 0, 0.016)), 0.0045, (0.66, 0.56, 0.44))
        marks.append(f"mark{k}")
    Y.prism("pointer", [(c.x + x, c.y + y) for x, y in ((-0.05, -0.008), (0.07, -0.008), (0.07, -0.028), (0.125, 0), (0.07, 0.028), (0.07, 0.008), (-0.05, 0.008))], c.z + 0.020, c.z + 0.028, TEAL, bevel=0)
    C.mac((-1.22, 0.02, 0.01), 0.52, facing=50, aim_r=(20, 16, 0), aim_l=(66, 8, 0), mood="happy")
    every = arrows + marks
    return {"held": [(-1, "tla")], "every": every, "over": every + ["ball", "dial", "dial-face", "pointer", "dial-handle"], "bare": arrows + ["ball", "dial", "dial-face", "pointer", "dial-handle"] + marks, "least": {**{n: 0.5 for n in arrows}, **{n: 0.3 for n in marks}, "mark0": 0.1},
            "out": {"arrows": N, "lengthOfEach": STEP, "turnDegrees": round(360 / N, 4), "endsWhereItBegan": True, "marksOnTheDial": N}}


if __name__ == "__main__":
    C.SKY = (0.80, 0.91, 0.97)
    hero.run(NAME, build, ((0.0, -3.3, 2.85), (0.0, 0.22, 0.30), 41), (-0.5, -0.4, 0.8), size=hero.SCENE)
