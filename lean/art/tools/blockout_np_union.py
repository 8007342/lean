"""Block-out for the hero of `np-union`: two brass doors with a sign, and two notes, each with the mark of one door.

    blender-python lean/art/tools/blockout_np_union.py OUT_DIR [--draft]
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
import postroom as R  # noqa: E402

NAME, FLAT, ROUND = "np-union", (0.16, 0.42, 0.62), (0.78, 0.22, 0.18)


def sign(name, x, y, z, r, kind, lying=False, tilt=0):
    """The two forms: a flat bar and a round disc."""
    if kind == "flat":
        o = S.box(name, (x, y, z), (2.3 * r, 0.014, 0.75 * r), FLAT, rot=(tilt, 0, 0), bevel=0.003)
    else:
        o = S.cyl(name, (x, y, z), r, 0.014, ROUND, verts=40)
        o.rotation_euler = (math.radians(90 + tilt), 0, 0)
    return name


def build():
    C.start(False)
    R.room((0.36, 0.40, 0.56), (0.40, 0.32, 0.28))
    R.window(-1.32, 1.72, 1.0, 0.95, (0.08, 0.11, 0.28), 17)
    h = R.desk("counter", 0.0, 0.0, 3.0, 0.80, 0.78)
    doors, kinds = [], ("flat", "round")
    for x, k in zip((-0.27, 0.31), kinds):
        S.box(f"door-frame-{k}", (x, R.BACK - 0.03, 1.72), (0.52, 0.08, 0.64), R.WOOD_D, bevel=0.01)
        S.box(f"door-{k}", (x, R.BACK - 0.085, 1.72), (0.43, 0.04, 0.55), R.BRASS, bevel=0.012)
        S.sphere(f"door-knob-{k}", (x + 0.16, R.BACK - 0.13, 1.62), (0.024,) * 3, (0.62, 0.44, 0.18))
        doors += [f"door-{k}", sign(f"sign-{k}", x, R.BACK - 0.115, 1.80, 0.075, k)]
    x, y, w, d = 0.02, -0.12, 0.78, 0.30                    # the open box with two compartments
    S.box("box-floor", (x, y, h + 0.012), (w, d, 0.024), (0.60, 0.42, 0.26), bevel=0.003)
    for n, (dx, dy, a, b, t) in enumerate(((-w / 2, 0, 0.022, d, 0.13), (w / 2, 0, 0.022, d, 0.13), (0, 0, 0.022, d, 0.13), (0, -d / 2, w, 0.022, 0.08), (0, d / 2, w, 0.022, 0.13))):
        S.box(f"box{n}", (x + dx, y + dy, h + t / 2), (a, b, t), (0.72, 0.52, 0.32), bevel=0.004)
    notes = []
    for s, k in zip((-1, 1), kinds):                        # the notes lean on the back of the box, so that their marks are seen
        q = Vector((x + s * w / 4, y + 0.045, h + 0.135))
        S.box(f"note-{k}", q, (0.27, 0.012, 0.25), R.PAPER, rot=(-24, 0, 0), bevel=0.002)
        notes += [f"note-{k}", sign(f"mark-{k}", q.x, q.y + 0.006 - 0.014, q.z + 0.045, 0.045, k, tilt=-24)]
    C.tla((1.12, 0.66, 0), 1.36, facing=-14, tail=66)
    Y.apron((0.13, 0.17, 0.38), (0.20, 0.26, 0.50), (0.62, 0.50, 0.24))
    Y.look_down(-2)
    print("hands left", Y.reach(-1, (x + w / 2 + 0.03, y + 0.05, h + 0.17)))
    C.mac((-0.74, -0.02, h), 0.62, facing=14, aim_r=(20, 14, 0), aim_l=(104, 50, 0))
    p = Y.world("mac-hand_l")
    S.capsule("seal-grip", p + Vector((0, -0.03, -0.09)), p + Vector((0, -0.03, 0.09)), 0.02, R.WOOD_D)
    S.box("seal-flat", p + Vector((0, -0.03, 0.105)), (0.11, 0.05, 0.03), R.BRASS, bevel=0.005)
    S.sphere("seal-round", p + Vector((0, -0.03, -0.105)), (0.038, 0.038, 0.03), R.BRASS)
    every = doors + notes
    return {"every": every, "over": every, "bare": [n for n in every if n[:4] in ("sign", "mark", "note")], "least": {"note-flat": 0.4, "note-round": 0.4},
            "out": {"doors": 2, "notes": 2, "marks": {k: {"door": k, "note": k} for k in kinds}}}


if __name__ == "__main__":
    hero.run(NAME, build, ((0.0, -3.9, 2.05), (0.0, 0.2, 1.20), 42), (-0.3, -0.5, 0.8))
