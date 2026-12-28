"""Block-out for the hero of `polya-vinogradov`: nine arrows of one length, head to tail, on a round floor; the rope is the bound.

The arrows are values of a cubic character modulo 61, at 4, 5, ..., 12. They add up to 0, so the walk comes back to the ball. The rope is a part of
the exact layer: the walk stays inside it. It is drawn much too near: sqrt(61) log 61 is about 32 steps.

    blender-python lean/art/tools/blockout_polya_vinogradov.py OUT_DIR [--draft]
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

NAME, Q, RIM, CX = "polya-vinogradov", 61, 1.62, 0.42
EARTH, TEAL, ROPE, ROPE_L = (0.90, 0.82, 0.64), (0.10, 0.50, 0.49), (0.72, 0.54, 0.32), (0.82, 0.65, 0.42)


def walk():
    log, v = {}, 1
    for k in range(Q - 1):                                  # the cubic character that sends 2 to a third of a turn; 2 is a primitive root
        log[v] = k
        v = v * 2 % Q
    assert len(log) == Q - 1
    pts = [Vector((0, 0))]
    for m in range(4, 13):
        a = 2 * math.pi * log[m] / 3
        pts.append(pts[-1] + Vector((math.cos(a), math.sin(a))))
    assert len(pts) == 10 and pts[-1].length < 1e-6, "nine steps, and back at the start"
    n = 9
    seg = lambda i, t: pts[i].lerp(pts[i + 1], t / 20)
    assert all(min((seg(i, a) - seg(k, b)).length for a in range(21) for b in range(21)) > 0.8 for i in range(n) for k in range(i + 2, n) if (i, k) != (0, n - 1)), "one simple loop"
    lo, hi = [Vector((f(p.x for p in pts), f(p.y for p in pts))) for f in (min, max)]
    mid = (lo + hi) / 2
    far = max((p - mid).length for p in pts)
    step = 0.66 * RIM / far
    return [(p - mid) * step for p in pts], step, far


def build():
    pts, step, far = walk()
    C.start(False)
    S.box("terrace", (0, 8, -0.1), (50, 30, 0.2), (0.62, 0.74, 0.46), bevel=0)
    for i in range(-7, 8):
        S.sphere(f"bush{i}", (1.1 * i, 6.5 + 0.3 * (i % 2), 0.2), (0.85, 0.4, 0.55), (0.42, 0.60, 0.38) if i % 2 else (0.46, 0.64, 0.40))
    S.cyl("floor", (CX, 0, 0.004), RIM, 0.012, EARTH, verts=128)
    C.torus("rope", (CX, 0, 0.035), RIM, 0.036, ROPE)
    twist = []
    for i in range(72):
        a = 2 * math.pi * i / 72
        twist.append(S.sphere(f"twist{i}", (CX + RIM * math.cos(a), RIM * math.sin(a), 0.05), (0.035, 0.035, 0.031), ROPE_L).name)
    arrows, w = [], 0.034
    for k in range(9):
        a, b = pts[k] + Vector((CX, 0)), pts[k + 1] + Vector((CX, 0))
        d = (b - a).normalized()
        n, h = Vector((-d.y, d.x)), b - d * 0.15
        assert abs((b - a).length - step) < 1e-6, "one length"
        out = [a + n * w / 2, a - n * w / 2, h - n * w / 2, h - n * 0.072, b, h + n * 0.072, h + n * w / 2]
        Y.prism(f"arrow{k}", [tuple(q) for q in out], 0.012, 0.040, TEAL, bevel=0.003)
        arrows.append(f"arrow{k}")
    assert all(q.length < 0.7 * RIM for q in pts), "the walk stays well inside the rope"
    s = pts[0] + Vector((CX, 0))
    S.sphere("ball", (s.x, s.y, 0.085), (0.062,) * 3, (0.95, 0.50, 0.18))
    C.tla((-1.72, 0.85, 0), 1.12, facing=24)
    Y.tail_out(-1)
    C.F.ring("scarf", bpy.data.objects["tla-body"], (0, -0.01, 0.71), 0.125, 0.036, (0.92, 0.62, 0.30))
    Y.look_down(-4)
    C.mac((-1.42, -0.88, 0), 0.50, facing=48, aim_r=(20, 16, 0), aim_l=(20, 16, 0), mood="happy")
    every = arrows + ["rope", "ball"]
    more = twist
    return {"gap": 40, "every": every, "over": every + more, "bare": every + more, "least": {**{n: 0.5 for n in arrows}, "rope": 0.3},
            "out": {"modulus": Q, "character": "cubic, 2 goes to a third of a turn", "at": [4, 12], "arrows": 9, "lengthOfEach": round(step, 4), "endsWhereItBegan": True, "ropeInSteps": round(RIM / step, 2)}}


if __name__ == "__main__":
    C.SKY = (0.80, 0.91, 0.97)
    hero.run(NAME, build, ((-0.05, -4.35, 3.55), (-0.05, 0.02, 0.24), 37), (-0.5, -0.4, 0.8))
