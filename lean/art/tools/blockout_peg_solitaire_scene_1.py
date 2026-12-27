"""Block-out for scene-1 of `peg-solitaire`: the end of the game. One marble is left, and the four other places where it could be are lit.

The program finds the five hollows itself: (row + column) and (row - column) must both be multiples of 3, as for the middle one.

    blender-python lean/art/tools/blockout_peg_solitaire_scene_1.py OUT_DIR [--draft]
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

import blockout_peg_solitaire as P  # noqa: E402

NAME, LAST, GLOW = "peg-solitaire-scene-1", (3, 3), (0.62, 0.40, 0.24)


def build():
    H, _, hollows, marbles = P.build()
    five = [h for h in H if (h[0] + h[1]) % 3 == 0 and (h[0] - h[1]) % 3 == 0]
    assert sorted(five) == [(0, 3), (3, 0), (3, 3), (3, 6), (6, 3)]
    for o in list(bpy.data.objects):
        if o.name.startswith(("marble", "glint", "flying", "sucker")):
            bpy.data.objects.remove(o, do_unlink=True)
    S.sphere("last", P.at(LAST, 0.062), (P.MR,) * 3, P.GLASS)
    S.sphere("glintlast", P.at(LAST, 0.062) + Vector((0.026, -0.030, 0.066)), (0.017, 0.013, 0.010), (1.0, 0.93, 0.70))
    lit = []
    for r, c in five:
        if (r, c) != LAST:
            n = f"hollow{r}{c}"
            bpy.data.objects[n].data.materials[0] = S.mat(GLOW)
            C.torus(f"ring{r}{c}", P.at((r, c), 0.006), 0.113, 0.013, (1.0, 0.84, 0.42))
            lit += [n, f"ring{r}{c}"]
    p = Vector((bpy.data.objects["pouch"].data.vertices[-1].co))                  # the pouch is full: marbles look out of it
    top = Vector((sum(v.co.x for v in bpy.data.objects["pouch"].data.vertices) / len(bpy.data.objects["pouch"].data.vertices), sum(v.co.y for v in bpy.data.objects["pouch"].data.vertices) / len(bpy.data.objects["pouch"].data.vertices), p.z))
    for i, (x, y, z) in enumerate(((-0.045, -0.01, 0.045), (0.045, 0.0, 0.05), (0.0, -0.045, 0.05), (0.0, 0.03, 0.085))):
        S.sphere(f"in-pouch{i}", top + Vector((x, y, z)), (0.048,) * 3, P.GLASS)
    every = hollows + [n for n in lit if n[0] == "r"] + ["last"]
    return {"every": every, "over": every + ["glintlast"], "bare": ["last", "glintlast"], "least": {n: 0.3 for n in hollows}, "out": {"hollows": len(H), "marbles": 1, "at": LAST, "lit": [h for h in five if h != LAST]}}


if __name__ == "__main__":
    C.SKY = (0.26, 0.28, 0.46)
    hero.run(NAME, build, ((0.12, -2.35, 4.75), (0.12, 0.47, 0.0), 42), (0.5, -0.2, 0.85), size=hero.SCENE)
