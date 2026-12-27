"""Block-out for the hero of `dominoes`: the tray of 5 by 7 with three holes, and the 16 dominoes of the page.

    blender-python lean/art/tools/blockout_dominoes.py OUT_DIR [--draft]
        # OUT_DIR/dominoes.png (1600x1000), -bare.png, -mask.png, -overlay.png (exact.py) and counts.json

The holes and the dominoes are read from the right board of lean/figures/dominoes-covered.html and tried again here. Row 0 is the far row.
15 dominoes lie, and the last one, at the right edge, is just above its place. Each bowl has 16 pebbles, one for each square of its colour.
"""
import json
import math
import os
import re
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

NAME, M, N, U, CX, CY, TOP = "dominoes", 5, 7, 0.27, -0.12, -0.10, 0.20
DARK, LIGHT, WOOD, WALNUT, PIT = (0.22, 0.40, 0.31), (0.95, 0.90, 0.77), (0.66, 0.48, 0.31), (0.50, 0.31, 0.19), (0.09, 0.08, 0.08)
STEP, STEP_D, PINE = (0.80, 0.74, 0.66), (0.66, 0.60, 0.54), (0.20, 0.38, 0.30)


def page():
    s = open(os.path.join(HERE, "../../figures/dominoes-covered.html")).read()
    x0, y0, w = 159, 10, 21
    rects = [tuple(map(float, r)) for r in re.findall(r'<rect x="([\d.]+)" y="([\d.]+)" width="([\d.]+)" height="([\d.]+)"', s)]
    D = []
    for x, y, a, b in rects:
        if x > x0 - 2:
            r, c = int((y - y0) // w), int((x - x0) // w)
            D.append(((r, c), (r, c + 1)) if a > b else ((r, c), (r + 1, c)))
    cross = []
    for d in re.findall(r'<path d="([^"]*)" fill="none" style="stroke:var\(--soft\)', s):
        cross += [(int(x), int(y)) for x, y in re.findall(r"M(\d+) (\d+)l21 21m0 -21l-21 21", d)]
    H = sorted({((y - y0) // w, (x - x0) // w) for x, y in cross if x >= x0})
    return H, D


def check_numbers():
    H, D = page()
    seen = [q for d in D for q in d]
    assert len(H) == 3 and len(D) == 16 and len(seen) == len(set(seen)) == 32 and not set(H) & set(seen)
    assert set(H) | set(seen) == {(r, c) for r in range(M) for c in range(N)}, "holes and dominoes make up the whole tray"
    assert all(abs(a[0] - b[0]) + abs(a[1] - b[1]) == 1 for a, b in D)
    dark = [sum((r + c) % 2 == k for r, c in seen) for k in (0, 1)]
    assert dark == [16, 16] and all((r + c) % 2 == 0 for r in (0, M - 1) for c in (0, N - 1)), "as many dark as light squares, and dark corners"
    right = [i for i, d in enumerate(D) if max(c for _, c in d) == N - 1]
    last = max(right, key=lambda i: -abs(sum(r for r, _ in D[i]) / 2 - 2))
    return H, D, last


def at(r, c, z):
    return Vector((CX + (c - (N - 1) / 2) * U, CY + ((M - 1) / 2 - r) * U, z))


def build():
    H, D, last = check_numbers()
    C.start(False)
    Y.ground((0.74, 0.68, 0.60))
    S.box("step", (0, 0.55, 0.045), (4.4, 3.2, 0.09), STEP, bevel=0.02)
    S.box("wall", (0, 2.45, 1.5), (10, 0.3, 3.0), (0.95, 0.86, 0.70), bevel=0)
    S.box("door-frame", (-0.55, 2.29, 1.1), (1.7, 0.06, 2.2), STEP_D, bevel=0.01)
    S.box("door", (-0.55, 2.25, 1.05), (1.46, 0.06, 2.1), PINE, bevel=0.01)
    for i in range(1, 4):
        S.box(f"door-line{i}", (-0.55 - 0.73 + 0.365 * i, 2.215, 1.05), (0.012, 0.01, 2.1), (0.13, 0.26, 0.20), bevel=0)
    S.sphere("door-knob", (0.02, 2.19, 0.95), (0.045,) * 3, (0.85, 0.66, 0.32))
    w, d, t = N * U, M * U, 0.07
    S.box("tray", (CX, CY, 0.125), (w + 2 * t, d + 2 * t, 0.07), WOOD, bevel=0.012)
    for s in (-1, 1):
        S.box(f"tray-x{s}", (CX + s * (w + t) / 2, CY, 0.175), (t, d + 2 * t, 0.10), WOOD, bevel=0.012)
        S.box(f"tray-y{s}", (CX, CY + s * (d + t) / 2, 0.175), (w, t, 0.10), WOOD, bevel=0.012)
    squares, holes, doms = [], [], []
    for r in range(M):
        for c in range(N):
            p, n = at(r, c, 0.170), f"sq{r}{c}"
            if (r, c) in H:
                S.box(n, (p.x, p.y, 0.1625), (U, U, 0.008), PIT, bevel=0)
                holes.append(n)
            else:
                S.box(n, p, (U, U, 0.03), LIGHT if (r + c) % 2 else DARK, bevel=0)
                squares.append(n)
    for i, (a, b) in enumerate(D):
        p = (at(*a, 0) + at(*b, 0)) / 2
        flat = a[0] == b[0]
        long, short = 2 * U - 0.075, U - 0.075
        z = 0.185 + 0.028 + (0.16 if i == last else 0)
        S.box(f"domino{i}", (p.x, p.y, z), (long if flat else short, short if flat else long, 0.056), WALNUT, bevel=0.02)
        doms.append(f"domino{i}")
    C.tla((CX - 0.42, CY + d / 2 + 0.50, 0.09), 1.12, facing=4, tail=66)
    Y.dress((0.93, 0.88, 0.78))
    Y.waistcoat(PINE, (0.28, 0.48, 0.38))
    for s in (-1, 1):                                       # the sleeves of the cardigan
        F.blob(f"cardigan{s}", bpy.data.objects[f"tla-arm_{'l' if s > 0 else 'r'}"], (s * 0.02, 0, -0.06), (0.094, 0.094, 0.105), PINE)
    Y.look_down(-10)
    b = Vector((CX - 0.42, CY + d / 2 + 0.20, 0.56))
    print("hands left", Y.reach(-1, b + Vector((-0.20, 0.10, 0.0))), Y.reach(1, b + Vector((0.20, 0.10, 0.0))))
    pebbles = []
    for s, col, k in ((-1, (0.16, 0.28, 0.22), "dark"), (1, (0.98, 0.95, 0.86), "light")):
        h = Y.world(f"tla-hand{s}")
        c = h + Vector((-s * 0.005, -0.09, 0.0))
        Y.bowl(f"bowl{k}", c, 0.165, (0.70, 0.45, 0.30))
        spots = [(0, 0)] + [(0.052 * math.cos(math.pi * i / 2.5), 0.052 * math.sin(math.pi * i / 2.5)) for i in range(5)] + [(0.106 * math.cos(math.pi * i / 5 + 0.3), 0.106 * math.sin(math.pi * i / 5 + 0.3)) for i in range(10)]
        assert len(spots) == 16
        for i, (x, y) in enumerate(spots):
            S.sphere(f"pebble-{k}{i}", c + Vector((x, y, 0.068 + 0.012 * (i > 5))), (0.027, 0.027, 0.02), col)
            pebbles.append(f"pebble-{k}{i}")
    p = bpy.data.objects[f"domino{last}"].location.copy()
    C.mac((CX + w / 2 + 0.52, p.y + 0.34, 0.09), 0.54, facing=-40, aim_r=(82, 0, 0), aim_l=(20, 16, 0), mood="happy")
    h = Y.world("mac-hand_r")
    tip = p + Vector((0.02, 0, -0.045))
    S.capsule("spatula-stick", h, tip + Vector((0.20, 0.06, 0.0)), 0.014, WOOD)
    o = S.box("spatula", tip + Vector((0.05, 0.0, 0.0)), (0.30, 0.42, 0.018), WOOD, bevel=0.005)
    Y.plants([(-1.85, 1.35, 0.18, 11), (1.85, 1.45, 0.18, 11)])
    return H, D, last, squares, holes, doms, pebbles


if __name__ == "__main__":
    os.makedirs(C.OUT, exist_ok=True)
    H, D, last, squares, holes, doms, pebbles = build()
    bpy.context.scene.display.light_direction = Vector((-0.5, -0.5, 0.8)).normalized()
    C.shot(NAME, (0.10, -3.0, 4.3), (0.10, 0.50, 0.24), 41)
    if "--draft" in sys.argv:
        sys.exit(0)
    every = squares + holes + doms + pebbles
    got = exact.layers(C.OUT, NAME, every, every, every,
                       [(["tray", "tray-x-1", "tray-x1", "tray-y-1", "tray-y1"], (CX - N * U / 2 - 0.03, CX + N * U / 2 + 0.03, CY - M * U / 2 - 0.03, CY + M * U / 2 + 0.03)),
                        exact.round_own_middle("bowldark"), exact.round_own_middle("bowllight")])
    seen = lambda L: min(got[t]["part_seen"] for t in L)
    out = {"size_px": [S.W, S.H], "tray": [M, N], "holes": [{"square": h, "px": got[f"sq{h[0]}{h[1]}"]["centre_px"], "part_seen": got[f"sq{h[0]}{h[1]}"]["part_seen"]} for h in H],
           "dominoes": [{"squares": d, "laid": i != last, "px": got[f"domino{i}"]["centre_px"], "part_seen": got[f"domino{i}"]["part_seen"]} for i, d in enumerate(D)],
           "darkSquares": 16, "lightSquares": 16, "pebblesInEachBowl": 16, "leastHoleSeen": seen(holes), "leastDominoSeen": seen(doms), "leastSquareSeen": seen(squares), "leastPebbleSeen": seen(pebbles)}
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump(out, f, indent=1)
    print({k: v for k, v in out.items() if k.startswith("least")})
    assert out["leastHoleSeen"] > 0.7 and out["leastDominoSeen"] > 0.75 and out["leastPebbleSeen"] > 0.4
    print("ok:blockout", NAME)
