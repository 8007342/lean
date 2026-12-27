"""Block-out for scene-1 of `liouville-space`: two hoops with one centre lie flat on the still water, round the same post.

They are the balls of the page with the radii R and 2R: the cut-off is 1 inside the small one and 0 outside the wide one.

    blender-python lean/art/tools/blockout_liouville_space_scene_1.py OUT_DIR [--draft]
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

NAME, SMALL, WIDE = "liouville-space-scene-1", 0.55, 1.10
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
    every = post(0, 0, 0)
    for k, (x, y) in enumerate(((-1.5, 2.6), (-3.0, 5.2), (-4.5, 7.8)), 1):                 # the row goes on behind, at the same height
        every += post(k, x, y)
    hoops = [C.torus("hoop-small", (0, 0, 0.012), SMALL, 0.016, (0.86, 0.48, 0.30)).name, C.torus("hoop-wide", (0, 0, 0.012), WIDE, 0.020, (0.24, 0.52, 0.56)).name]
    a = math.radians(195)
    mx, my = 0.825 * math.cos(a), 0.825 * math.sin(a)
    assert WIDE == 2 * SMALL, "the radii R and 2R of the page"
    assert SMALL + 0.02 < math.hypot(mx, my) - 0.20 and math.hypot(mx, my) + 0.20 < WIDE - 0.02, "the pad lies between the hoops"
    pad("pad", mx, my, 0.20)
    C.mac((mx, my, 0.016), 0.48, facing=66, aim_l=(22, 14, 0), mood="curious")
    bpy.data.objects["mac-body"].rotation_euler.x += math.radians(20)
    g = Vector((SMALL * math.cos(a), SMALL * math.sin(a), 0.02))
    print("mac hand", Y.reach(1, g, "mac"))
    S.capsule("small-handle", Y.world("mac-hand_l"), g, 0.010, (0.86, 0.48, 0.30))
    for i in range(7):                                      # the pier, on the right
        S.box(f"plank{i}", (1.95, -1.25 + 0.21 * i, 0.16), (1.10, 0.19, 0.05), PIER if i % 2 else (0.60, 0.48, 0.37), bevel=0.008)
    for i, (x, y) in enumerate(((1.46, -1.2), (1.46, 0.0), (2.42, 0.0))):
        S.cyl(f"pile{i}", (x, y, 0.06), 0.05, 0.30, (0.40, 0.31, 0.25))
    C.tla((1.78, -0.38, 0.185), 1.12, facing=-40, tail=70)
    Y.dress((0.86, 0.80, 0.78))
    bpy.data.objects["tla-body"].rotation_euler.x += math.radians(16)
    Y.look_down(-4)
    b = math.radians(-14)
    g = Vector((WIDE * math.cos(b), WIDE * math.sin(b), 0.02))
    print("hand left", Y.reach(-1, g + Vector((0.12, 0, 0.35))))
    S.capsule("wide-handle", Y.world("tla-hand-1"), g, 0.013, (0.24, 0.52, 0.56))
    every += hoops
    return {"held": [(-1, "tla"), (1, "mac")], "every": every, "over": every + ["small-handle", "wide-handle"], "bare": hoops + ["small-handle", "wide-handle"], "least": {n: 0.3 for n in every},
            "out": {"hoops": 2, "radii": [SMALL, WIDE], "wideIsTwiceTheSmall": True, "sameCentre": True, "water": "one level surface", "posts": 4}}


if __name__ == "__main__":
    C.SKY = (0.98, 0.87, 0.78)
    hero.run(NAME, build, ((0.42, -4.5, 1.95), (0.42, 0.25, 0.45), 36), (-0.6, 0.2, 0.8), size=hero.SCENE)
