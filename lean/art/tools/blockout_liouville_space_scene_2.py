"""Block-out for scene-2 of `liouville-space`: the row of posts goes on to the horizon, and the rings lie on one straight level line.

The camera is exactly as high as the rings. So in the picture too they lie on one level line, and the program measures it.

    blender-python lean/art/tools/blockout_liouville_space_scene_2.py OUT_DIR [--draft]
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

NAME, RING, COUNT, STEP = "liouville-space-scene-2", 0.75, 70, 1.15
WATER, SHORE, POST, WHITE, PIER = (0.70, 0.76, 0.80), (0.50, 0.58, 0.60), (0.42, 0.33, 0.27), (0.99, 0.99, 0.98), (0.56, 0.44, 0.34)


def lake():
    C.start(False)
    S.box("water", (0, 40, -0.05), (260, 110, 0.1), WATER, bevel=0)                         # one plain level surface
    for i, (x, r, h) in enumerate(((-38, 34, 7), (8, 40, 9), (52, 36, 7.5))):
        S.sphere(f"hill{i}", (x, 100, -1.0), (r, 5, h), (SHORE, (0.56, 0.64, 0.66))[i % 2])


def post(k, x, y, ring=0.75):
    S.cyl(f"post{k}", (x, y, 0.475), 0.045, 0.95, POST, verts=24)
    S.cyl(f"ring{k}", (x, y, ring), 0.055, 0.075, WHITE, verts=24)
    return [f"post{k}", f"ring{k}"]


def pad(name, x, y, r=0.24):
    """A lily pad: a flat round leaf with one notch."""
    a = [math.radians(-70 + 320 * i / 30) for i in range(31)]
    Y.prism(name, [(x, y)] + [(x + r * math.cos(t), y + r * math.sin(t)) for t in a], 0.002, 0.016, (0.38, 0.58, 0.40), bevel=0)


def build():
    lake()
    every, more = [], []
    for k in range(COUNT):
        n = post(k, 1.10, -1.15 + STEP * k, RING)
        if k < 12:
            every += n
        else:
            more += n
    for i in range(9):                                      # the end of the pier, on the left
        S.box(f"plank{i}", (-1.55 + 0.19 * i, -1.05, 0.13), (0.17, 1.05, 0.05), PIER if i % 2 else (0.60, 0.48, 0.37), bevel=0.008)
    for i, (x, y) in enumerate(((-0.10, -1.5), (-0.10, -0.6))):
        S.cyl(f"pile{i}", (x, y, 0.05), 0.05, 0.36, (0.40, 0.31, 0.25))
    C.tla((-0.70, -0.98, 0.155), 1.02, facing=34, tail=-70)
    Y.dress((0.86, 0.80, 0.78))
    print("hands left", Y.reach(1, (-0.38, -1.30, 0.62)), Y.reach(-1, (-0.62, -1.36, 0.62)))
    a, b = Y.world("tla-hand-1"), Y.world("tla-hand1")
    m = (a + b) / 2 + Vector((0.02, -0.03, 0.05))
    S.box("level", m, (0.40, 0.045, 0.060), (0.80, 0.62, 0.34), bevel=0.006)                  # a spirit level, held level
    S.capsule("level-glass", m + Vector((-0.06, -0.022, 0.004)), m + Vector((0.06, -0.022, 0.004)), 0.014, (0.66, 0.86, 0.60))
    S.sphere("bubble", m + Vector((0, -0.036, 0.007)), (0.014, 0.006, 0.008), WHITE)
    pad("pad", 0.42, -1.05, 0.23)
    C.mac((0.35, -1.18, 0.016), 0.35, facing=40, aim_r=(20, 14, 0), aim_l=(20, 14, 0), mood="curious")
    return {"gap": 40, "every": every, "over": every + more, "bare": every + more, "least": {n: 0.3 for n in every}, "out": {"posts": COUNT, "postsMeasured": 12, "ringHeight": RING}}


def after():
    ys = [round(hero.on_picture((1.10, -1.15 + STEP * k, RING))[1] * S.H, 3) for k in range(COUNT)]
    xs = [round(hero.on_picture((1.10, -1.15 + STEP * k, RING))[0] * S.W, 1) for k in range(COUNT)]
    assert max(ys) - min(ys) < 0.01, "all rings are on one level line in the picture"
    print("rings on the line", ys[0], "last two", xs[-2:])
    return {"ringsAreOnTheLinePx": round(S.H - ys[0], 1), "ringsX": xs[:12]}


if __name__ == "__main__":
    C.SKY = (0.98, 0.87, 0.78)
    hero.run(NAME, build, ((0.10, -4.4, RING), (0.10, 0.0, RING), 40), (-0.6, 0.2, 0.8), after, size=hero.SCENE)
