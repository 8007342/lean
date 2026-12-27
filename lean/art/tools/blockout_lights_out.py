"""Block-out for the hero of `lights-out`: 25 niches with lamps, and the five lamps that a press in the middle turns on.

    blender-python lean/art/tools/blockout_lights_out.py OUT_DIR [--draft]
        # OUT_DIR/lights-out.png (1600x1000), -bare.png, -mask.png, -overlay.png (exact.py) and counts.json

A niche is (row, column) from 0; row 0 is the upper row. Before the press all lamps were dark; after the press on (2, 2) five are lit.
The felt finger goes up between two columns, so that it hides no lamp.
"""
import json
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import bpy  # noqa: E402
from mathutils import Vector  # noqa: E402
import blockout_classics as C  # noqa: E402
import courtyard as Y  # noqa: E402
import exact  # noqa: E402
import figures as F  # noqa: E402
import scene as S  # noqa: E402

NAME, N, U, CX, CZ, WY = "lights-out", 5, 0.37, -0.42, 1.52, 1.0
PLASTER, EDGE, DARK, OFF = (0.40, 0.39, 0.50), (0.50, 0.48, 0.58), (0.17, 0.17, 0.28), (0.44, 0.46, 0.56)
GLOW, ON, WARM = (0.80, 0.50, 0.20), (1.0, 0.86, 0.42), (0.86, 0.66, 0.42)
PRESS = (2, 2)


def press(lit, p):
    r, c = p
    return lit ^ {s for s in ((r, c), (r - 1, c), (r + 1, c), (r, c - 1), (r, c + 1)) if 0 <= s[0] < N and 0 <= s[1] < N}


def check_numbers():
    lit = press(set(), PRESS)
    assert lit == {(2, 2), (1, 2), (3, 2), (2, 1), (2, 3)}
    return lit


def at(r, c):
    return CX + (c - 2) * U, CZ + (2 - r) * U


def arch(x, z, w, h, n=16):
    """An outline with a round top, against the clock; (x, z) is the middle."""
    low, r = z - h / 2, w / 2
    top = z + h / 2 - r
    return [(x - r, low), (x + r, low)] + [(x + r * math.cos(math.pi * i / n), top + r * math.sin(math.pi * i / n)) for i in range(n + 1)]


def build():
    lit = check_numbers()
    C.start(False)
    S.box("ground", (0, 0, -0.05), (12, 8, 0.1), (0.33, 0.33, 0.44), bevel=0)
    S.box("wall", (0, WY + 0.1, 2.0), (12, 0.2, 4.0), PLASTER, bevel=0)
    S.box("wall-foot", (0, WY - 0.01, 0.1), (12, 0.06, 0.2), (0.30, 0.27, 0.38), bevel=0.01)
    niches, lamps = [], []
    for r in range(N):
        for c in range(N):
            x, z = at(r, c)
            on = (r, c) in lit
            Y.front(f"edge{r}{c}", arch(x, z, 0.262, 0.302), WY - 0.012, WY + 0.05, WARM if on else EDGE)
            Y.front(f"niche{r}{c}", arch(x, z, 0.222, 0.262), WY - 0.018, WY + 0.05, GLOW if on else DARK)
            S.box(f"foot{r}{c}", (x, WY - 0.03, z - 0.112), (0.10, 0.04, 0.03), (0.24, 0.23, 0.32), bevel=0.006)
            S.sphere(f"lamp{r}{c}", (x, WY - 0.05, z - 0.03), (0.068, 0.05, 0.074), ON if on else OFF)
            niches += [f"edge{r}{c}", f"niche{r}{c}", f"foot{r}{c}"]
            lamps.append(f"lamp{r}{c}")
    gap = CX + 0.5 * U                                      # between the columns 2 and 3
    C.mac((gap + 0.02, 0.42, 0.0), 0.5, facing=-14, aim_r=(20, 18, 0), aim_l=(20, 18, 0), mood="happy")
    bpy.context.view_layer.update()
    arm = bpy.data.objects["mac-arm_l"]
    arm.rotation_euler = (math.radians(-170), 0, 0)
    hand = Y.world("mac-hand_l")
    x, z = at(*PRESS)
    FELT = (0.62, 0.33, 0.40)
    pts = [hand, (gap + 0.03, 0.70, hand.z + 0.18), (gap, WY - 0.17, 0.95), (gap, WY - 0.17, z - 0.22), (gap - 0.02, WY - 0.17, z - 0.09), (x + 0.075, WY - 0.12, z - 0.045)]
    C.tube("finger", [Vector(p) for p in pts], 0.021, FELT)
    S.sphere("finger-tip", (x + 0.07, WY - 0.115, z - 0.04), (0.03, 0.03, 0.03), FELT)
    C.tla((1.22, 0.42, 0), 1.3, facing=-30, tail=-58)
    Y.dress((0.80, 0.78, 0.82))
    body = bpy.data.objects["tla-body"]
    v, f, n = [], [], 40                                    # the poncho: a wide cape that falls to a point in front
    for k, (zz, r) in enumerate(((0.36, 0.33), (0.50, 0.275), (0.63, 0.205), (0.735, 0.13))):
        for i in range(n):
            a = 2 * math.pi * i / n
            drop = 0.09 * (1 - k / 3) * max(0.0, -math.sin(a)) ** 3
            v.append((r * math.cos(a), -0.01 + 0.88 * r * math.sin(a), zz - drop))
    for k in range(3):
        f += [(k * n + i, k * n + (i + 1) % n, (k + 1) * n + (i + 1) % n, (k + 1) * n + i) for i in range(n)]
    Y.mesh("poncho", v, f, (0.17, 0.24, 0.46), 0.014).parent = body
    F.blob("poncho-button", body, (0, -0.215, 0.60), (0.026, 0.014, 0.026), (0.98, 0.80, 0.30))
    Y.look_down(-15)
    base = Y.world("tla-body")
    print("hands left", Y.reach(-1, base + Vector((-0.46, -0.30, 0.66))), Y.reach(1, base + Vector((0.36, -0.30, 0.42))))
    h = Y.world("tla-hand-1")
    d = h + Vector((-0.04, -0.05, 0.10))                    # the tally drum on a stick: one red and one white side
    S.capsule("drum-stick", d + Vector((0, 0, -0.26)), d, 0.013, (0.62, 0.42, 0.26))
    S.cyl("drum-red", d + Vector((0, 0.0, 0.10)), 0.115, 0.03, (0.78, 0.22, 0.18)).rotation_euler = (math.radians(90), 0, math.radians(-24))
    S.cyl("drum-white", d + Vector((0.012, 0.028, 0.10)), 0.115, 0.03, (0.95, 0.93, 0.88)).rotation_euler = (math.radians(90), 0, math.radians(-24))
    S.pot("pot0", -1.72, 0.60, 0, 0.2, 0.27)
    for j in range(11):
        a = 2 * math.pi * j / 11
        u, w, k = math.cos(a), math.sin(a), 0.8 + 0.2 * (j % 3)
        C.tube(f"lf{j}", [(-1.72, 0.60, 0.26), (-1.72 + 0.15 * u, 0.60 + 0.15 * w, 0.26 + 0.22 * k), (-1.72 + 0.35 * u, 0.60 + 0.35 * w, 0.26 + 0.2 * k)], 0.04, (0.20, 0.36, 0.30) if j % 2 else (0.15, 0.29, 0.26), [0.6, 1, 0.2])
    return lit, niches, lamps


if __name__ == "__main__":
    os.makedirs(C.OUT, exist_ok=True)
    lit, niches, lamps = build()
    bpy.context.scene.display.light_direction = Vector((-0.4, -0.7, 0.6)).normalized()
    C.shot(NAME, shadows=False, loc=(0.16, -5.2, 1.62), target=(0.16, 1.0, 1.17), lens=47)
    if "--draft" in sys.argv:
        sys.exit(0)
    panels = [n for n in niches if n.startswith("niche")]
    got = exact.layers(C.OUT, NAME, panels + lamps, niches + lamps, niches + lamps)
    out = {"size_px": [S.W, S.H], "niches": len(panels), "lamps": len(lamps), "pressed": PRESS, "lit": sorted(lit), "dark": len(lamps) - len(lit),
           "leastNicheSeen": min(got[t]["part_seen"] for t in panels), "leastLampSeen": min(got[t]["part_seen"] for t in lamps), "lamp_px": {t: got[t]["centre_px"] for t in lamps}}
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump(out, f, indent=1)
    print({k: v for k, v in out.items() if "Seen" in k}, [t for t in lamps if got[t]["part_seen"] < 0.95])
    assert out["leastLampSeen"] > 0.75 and out["leastNicheSeen"] > 0.4
    print("ok:blockout", NAME)
