"""Block-out for the hero of `ns-periodic-uniqueness`: two boards with the same groove, the same start mark, and the ball at the same place.

    blender-python lean/art/tools/blockout_ns_periodic_uniqueness.py OUT_DIR

Same start and same push: the same flow. Asserted: the second board is the first one moved sideways, point by point.
"""
import json
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bpy  # noqa: E402
from mathutils import Vector  # noqa: E402
import blockout_classics as C  # noqa: E402
import blockout_ns_plane_global as P  # noqa: E402  (the same workshop)
import exact  # noqa: E402
import scene as S  # noqa: E402

NAME = "ns-periodic-uniqueness"
S.W, S.H = 1600, 1000
TOP, WIDE, LONG, THICK, NOW, BALL = 0.5, 0.86, 1.12, 0.06, 0.68, 0.058      # table; a board; part of the way that the balls have rolled; their radius
MIDS = [Vector((-0.53, -0.05, TOP)), Vector((0.41, -0.05, TOP))]
BOARD, EDGE, GROOVE, GROOVE_L, YELLOW, TEAL = (0.88, 0.74, 0.52), (0.72, 0.55, 0.35), (0.3, 0.19, 0.12), (0.42, 0.28, 0.18), (0.97, 0.79, 0.12), (0.05, 0.55, 0.56)


def way(t):
    """The groove on a board, seen from its middle: one flat wave from left to right, without a fork. Not from back to front: that looked like the digit 2."""
    return Vector((-0.34 + 0.68 * t, 0.085 * math.sin(2 * math.pi * 1.5 * t), 0))


def strip(name, at, half, z, color):
    n, vs = 160, []
    for i in range(n + 1):
        t = i / n
        u = (way(min(1, t + 0.004)) - way(max(0, t - 0.004))).normalized()
        s = Vector((-u.y, u.x, 0)) * half
        vs += [at + way(t) + s + Vector((0, 0, z)), at + way(t) - s + Vector((0, 0, z))]
    me = bpy.data.meshes.new(name)
    me.from_pydata(vs, [], [(2 * i, 2 * i + 1, 2 * i + 3, 2 * i + 2) for i in range(n)])
    me.materials.append(S.mat(color))
    o = bpy.data.objects.new(name, me)
    bpy.context.scene.collection.objects.link(o)


def build():
    C.start(False)
    P.room()
    for o in list(bpy.data.objects):
        if o.name.startswith(("floorpot", "basket", "tree")):
            bpy.data.objects.remove(o, do_unlink=True)
    S.bench(TOP, (2.5, 1.5), y=0.05)
    for k, m in enumerate(MIDS):
        S.box(f"board{k}", m + Vector((0, 0, THICK / 2)), (WIDE, LONG, THICK), BOARD, bevel=0.008)
        strip(f"groove{k}", m, 0.044, THICK + 0.0015, GROOVE_L)
        strip(f"groove-deep{k}", m, 0.03, THICK + 0.0025, GROOVE)
        S.cyl(f"start{k}", m + way(0) + Vector((0, 0, THICK + 0.005)), 0.058, 0.008, YELLOW, verts=64)
        S.sphere(f"ball{k}", m + way(NOW) + Vector((0, 0, THICK + BALL - 0.012)), (BALL,) * 3, TEAL)
    bpy.context.view_layer.update()
    for n in ("board", "groove", "groove-deep", "start", "ball"):
        a, b = (bpy.data.objects[f"{n}{k}"] for k in (0, 1))
        assert len(a.data.vertices) == len(b.data.vertices) and all((b.matrix_world @ q.co - a.matrix_world @ p.co - (MIDS[1] - MIDS[0])).length < 1e-5 for p, q in zip(a.data.vertices, b.data.vertices)), "the two boards are the same"
    over = [o.name for o in bpy.data.objects if o.name.startswith(("board", "groove", "start", "ball"))]
    C.tla((-0.02, 1.12, 0), 1.3, facing=0, aim_r=(24, 14, 0), aim_l=(24, 14, 0), tail=58)
    S.capsule("tla-pencil", (0.3, -0.18, 0.12), (0.42, -0.02, 0.2), 0.014, YELLOW).parent = bpy.data.objects["tla-head"]
    C.mac((1.1, 0.3, TOP), 0.54, facing=-34, aim_r=(20, 16, 0), aim_l=(20, 16, 0), mood="happy")
    for o in bpy.data.objects:
        if o.name in over or o.name.startswith(("plank", "shelf", "pot", "leaf")):
            o.display.show_shadows = False
    return over, [f"{n}{k}" for n in ("ball", "start") for k in (0, 1)], {"boards": 2, "groovesInEach": 1, "balls": 2, "partOfTheWay": NOW}


if __name__ == "__main__":
    os.makedirs(C.OUT, exist_ok=True)
    over, ask, facts = build()
    C.SKY = P.EVENING
    bpy.context.scene.display.light_direction = Vector(((0.2, 0.2, 0.96))).normalized()
    C.shot(NAME, (0.0, -2.85, 2.45), (0.0, 0.25, 0.66), 34)
    seen = {k: v["part_seen"] for k, v in exact.layers(C.OUT, NAME, ask, over, bare=over).items()}
    print(seen)
    assert min(seen.values()) > 0.8
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump({**facts, "partSeen": seen, "size_px": [S.W, S.H]}, f, indent=1)
    print("ok:blockout", NAME)
