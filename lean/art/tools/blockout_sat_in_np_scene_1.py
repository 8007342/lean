"""Block-out for scene-1 of `sat-in-np`: only y is true. In the front tray both tokens lie flat, so the formula is false.

    blender-python lean/art/tools/blockout_sat_in_np_scene_1.py OUT_DIR [--draft]
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import bpy  # noqa: E402,F401  (before mathutils)
import blockout_classics as C  # noqa: E402
import courtyard as Y  # noqa: E402
import hero  # noqa: E402
import postroom as R  # noqa: E402
import sat_shelf as T  # noqa: E402
import scene as S  # noqa: E402

NAME, TRUE = "sat-in-np-scene-1", {"y"}


def build():
    lit = T.values(TRUE)
    assert lit == [[False, False], [True, False]] and not all(any(c) for c in lit), "the front tray has no token that stands: the formula is false"
    C.start(False)
    R.room((0.86, 0.84, 0.90), (0.66, 0.56, 0.44))
    R.window(-1.10, 1.95, 1.30, 1.05, (0.86, 0.93, 0.96))
    h = R.desk("shelf", 0.0, 0.08, 2.60, 1.10, 0.62, (0.80, 0.66, 0.47))
    parts = T.flags(TRUE, (-0.62, -0.26, 0.10), 0.42, h, 0.54)
    parts += T.tray("tray-front", 0.18, -0.29, h, lit[0], 0.72, 0.36, 0.102) + T.tray("tray-back", 0.72, 0.22, h, lit[1], 0.72, 0.36, 0.102)
    C.mac((-0.92, -0.16, h), 0.46, facing=38, aim_r=(20, 14, 0), aim_l=(20, 14, 0), mood="puzzled")
    C.tla((1.72, 0.52, 0), 0.94, facing=-22)
    Y.tail_out(1)
    Y.dress((0.62, 0.50, 0.76))
    Y.look_down(-6)
    every = [n for n in parts if n.startswith("flag-") or "-token" in n]
    return {"gap": 40, "every": every, "over": parts, "bare": parts, "least": {n: 0.45 for n in every},
            "out": {"formula": "(x or not y) and (y or z)", "true": sorted(TRUE), "flags": {v: v in TRUE for v in "xyz"}, "trayFront": lit[0], "trayBack": lit[1], "formulaIsTrue": False}}


if __name__ == "__main__":
    C.SKY = (0.90, 0.90, 0.92)
    hero.run(NAME, build, ((0.42, -2.9, 2.2), (0.42, 0.14, 0.76), 33, False), (-0.6, -0.4, 0.7), size=hero.SCENE)
