"""Block-out for the hero of `sat-in-np`: only z is true, and every tray has a token that stands upright.

    blender-python lean/art/tools/blockout_sat_in_np.py OUT_DIR [--draft]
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

NAME, TRUE = "sat-in-np", {"z"}


def build():
    lit = T.values(TRUE)
    assert lit == [[False, True], [False, True]] and all(any(c) for c in lit), "in both trays the right token stands: the formula is true"
    C.start(False)
    R.room((0.86, 0.84, 0.90), (0.66, 0.56, 0.44))
    R.window(-1.10, 1.95, 1.30, 1.05, (0.86, 0.93, 0.96))
    R.holes(0.75, 1.50, 5, 4)
    h = R.desk("shelf", 0.32, 0.08, 2.95, 1.16, 0.62, (0.80, 0.66, 0.47))
    parts = T.flags(TRUE, (-0.60, -0.22, 0.16), 0.24, h)
    parts += T.tray("tray-front", 0.78, -0.24, h, lit[0]) + T.tray("tray-back", 0.78, 0.36, h, lit[1])
    parts += T.strip(-0.18, -0.22, h)
    C.mac((1.50, 0.04, h), 0.48, facing=-46, aim_r=(20, 14, 0), aim_l=(20, 14, 0), mood="happy")
    C.tla((-1.62, 0.46, 0), 1.00, facing=22)
    Y.tail_out(-1)
    Y.dress((0.62, 0.50, 0.76))
    Y.look_down(-4)
    every = [n for n in parts if n.startswith("flag-") or "-token" in n] + ["leaf"]
    return {"gap": 40, "every": every, "over": parts, "bare": parts, "least": {n: 0.5 for n in every},
            "out": {"formula": "(x or not y) and (y or z)", "true": sorted(TRUE), "flags": {v: v in TRUE for v in "xyz"}, "trayFront": lit[0], "trayBack": lit[1], "formulaIsTrue": True, "leaves": 1}}


if __name__ == "__main__":
    C.SKY = (0.90, 0.90, 0.92)
    hero.run(NAME, build, ((-0.16, -3.6, 2.15), (-0.16, 0.10, 0.80), 36, False), (-0.6, -0.4, 0.7))
