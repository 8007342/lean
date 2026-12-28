"""Block-out for the picture of the Riemann page: a far ridge at dusk with a row of lights along its crest, and mist on both sides of it.

The lights stand at the heights of the first zeros of the zeta function on the critical line, one to scale, above and below the real axis. The numbers were calculated for
this picture and are rounded. The row leaves the picture on both sides, and the mist hides the slopes: the picture shows some zeros, and does not say whether all are like them.

    blender-python lean/art/tools/blockout_millennium_riemann.py OUT_DIR [--draft]
"""
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bpy  # noqa: E402,F401  (before mathutils)
import courtyard as Y  # noqa: E402
import hero  # noqa: E402
import lookout as L  # noqa: E402
import scene as S  # noqa: E402

NAME, U, FAR, CREST = "millennium-riemann", 0.80, 74.0, 0.6
ZEROS = [14.13, 21.02, 25.01, 30.42, 32.94, 37.59, 40.92, 43.33, 48.01, 49.77, 52.97, 56.45, 59.35, 60.83, 65.11, 67.08, 69.55, 72.07, 75.70, 77.14, 79.34, 82.91, 84.74, 87.43]
RIDGE, GLOW = (0.33, 0.34, 0.48), (1.0, 0.87, 0.48)


def build():
    assert all(a < b for a, b in zip(ZEROS, ZEROS[1:]))
    L.ground((0.42, 0.46, 0.52), (0.86, 0.72, 0.70))
    x = 60
    Y.mesh("ridge", [(-x, FAR, CREST), (x, FAR, CREST), (x, FAR - 13, L.LAND), (-x, FAR - 13, L.LAND)], [(0, 1, 2, 3)], RIDGE)
    lights = []
    for i, t in enumerate(ZEROS):
        for s in (-1, 1):
            lights.append(S.sphere(f"light{'-' if s < 0 else ''}{i + 1}", (s * U * t, FAR - 0.1, CREST + 0.62), (0.80,) * 3, GLOW).name)
    mist = L.mist("mist", 59, 55, 6.4, 2.4, (0.45, 0.43, 0.57), (0.62, 0.58, 0.68))
    L.friends((4, FAR, CREST), spy=False)
    assert mist                                             # ridge and mist are for the painter; only the lights are in the layer
    return {"every": ["ridge"], "over": lights, "bare": lights, "least": {"ridge": 0.15}, "out": {"zeros": ZEROS, "lights": len(lights), "scale": U, "crest": "straight"}}


def after():
    half = [hero.on_picture((U * t, FAR, CREST))[0] for t in ZEROS]
    assert half[0] < 1 < half[-1], "the row leaves the picture on both sides"
    y = round((1 - hero.on_picture((0, FAR, CREST))[1]) * S.H)
    return {"crestAtRow_px": y, "lightsInThePicture": 2 * sum(h < 1 for h in half)}


if __name__ == "__main__":
    L.run(NAME, build, after, glow=(GLOW, 13, 1.0))
