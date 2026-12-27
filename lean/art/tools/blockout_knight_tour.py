"""Block-out for the hero of `knight-tour`: the closed tour `six` of lean/LeanBoard/Knight/Tour.lean, as a cord over 36 slabs in the snow.

    blender-python lean/art/tools/blockout_knight_tour.py OUT_DIR [--draft]
        # OUT_DIR/knight-tour.png (1600x1000), -bare.png, -mask.png, -overlay.png (exact.py) and counts.json

The list is read from the Lean file, and each square and each move is tried again here. Row 0 is the far row, column 0 is on the left, as on
the page. A piece of cord is a straight line from the middle of one slab to the middle of the next. The heights of the cord on the slabs are
chosen so that, where two pieces cross, one lies clearly over the other. The bow is on slab (0, 0), where the tour starts and ends.
"""
import json
import os
import random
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
from blockout_sperner import kneel  # noqa: E402

NAME, N, U, CX, CY = "knight-tour", 6, 0.335, 0.02, -0.02
TOP, R = 0.06, 0.0135
SLATE, GAP, CORD, COAT, MITT = (0.80, 0.83, 0.90), (0.42, 0.46, 0.55), (0.46, 0.13, 0.66), (0.40, 0.22, 0.44), (0.55, 0.57, 0.62)


def tour():
    s = open(os.path.join(HERE, "../../LeanBoard/Knight/Tour.lean")).read()
    T = [(int(a), int(b)) for a, b in re.findall(r"\((\d+), (\d+)\)", re.search(r"def six [^\[]*\[([^\]]*)\]", s).group(1))]
    assert len(T) == len(set(T)) == 36 and all(0 <= r < N and 0 <= c < N for r, c in T), "every slab once"
    steps = list(zip(T, T[1:] + T[:1]))
    assert all(sorted((abs(a[0] - b[0]), abs(a[1] - b[1]))) == [1, 2] for a, b in steps), "every piece is a move of a knight, the last one too"
    return T, steps


def crossings(steps):
    """(i, t, j, u): piece i at its part t meets piece j at its part u, away from the ends."""
    out = []
    for i, (a, b) in enumerate(steps):
        for j in range(i + 1, len(steps)):
            c, d = steps[j]
            e, f, g = (b[0] - a[0], b[1] - a[1]), (d[0] - c[0], d[1] - c[1]), (c[0] - a[0], c[1] - a[1])
            den = e[0] * f[1] - e[1] * f[0]
            if den:
                t, u = (g[0] * f[1] - g[1] * f[0]) / den, (g[0] * e[1] - g[1] * e[0]) / den
                if 0 < t < 1 and 0 < u < 1:
                    out.append((i, t, j, u))
    return out


def heights(cross):
    """A height for each of the 36 turns, so that crossing pieces are as far apart as we can get them."""
    rnd, best = random.Random(1), (-1, None)
    gap = lambda h: min(abs(h[i] + t * (h[(i + 1) % 36] - h[i]) - h[j] - u * (h[(j + 1) % 36] - h[j])) for i, t, j, u in cross)
    for _ in range(12):
        h = [rnd.random() for _ in range(36)]
        g = gap(h)
        for _ in range(2500):
            k, old = rnd.randrange(36), None
            old, h[k] = h[k], rnd.random()
            new = gap(h)
            if new >= g:
                g = new
            else:
                h[k] = old
        best = max(best, (g, list(h)))
    return best


def at(s, z):
    return Vector((CX + (s[1] - 2.5) * U, CY + (2.5 - s[0]) * U, z))


def build():
    T, steps = tour()
    cross = crossings(steps)
    gap, h = heights(cross)
    lift = 0.07
    print("crossings", len(cross), "least gap", round(gap * lift, 4))
    C.start(False)
    half = N * U / 2
    Y.ground(Y.SNOW)
    Y.wall(2.75, (0.80, 0.80, 0.86), (0.62, 0.56, 0.62), snow=True)
    Y.plants([(-2.2, 1.45, 0.18, 11), (0.55, 2.2, 0.15, 9), (2.2, 0.7, 0.18, 11)], snow=True)
    Y.well(1.75, 1.85, 0.36, (0.66, 0.68, 0.75), (0.45, 0.34, 0.30), snow=True)
    S.box("bed", (CX, CY, 0.012), (2 * half + 0.05, 2 * half + 0.05, 0.024), GAP, bevel=0.004)
    slabs, cords = [], []
    for r in range(N):
        for c in range(N):
            p = at((r, c), 0)
            S.box(f"slab{r}{c}", (p.x, p.y, TOP / 2 + 0.006), (U - 0.022, U - 0.022, TOP - 0.012), SLATE, bevel=0.012)
            slabs.append(f"slab{r}{c}")
    z = [TOP + R + lift * v for v in h]
    z[0] = TOP + R + 0.02
    for i, (a, b) in enumerate(steps):
        S.capsule(f"cord{i}", at(a, z[i]), at(b, z[(i + 1) % 36]), R, CORD)
        cords.append(f"cord{i}")
    k = at((0, 0), z[0] + 0.015)
    for s in (-1, 1):                                       # the bow
        C.tube(f"bow{s}", [k, k + Vector((s * 0.05, 0.035, 0.03)), k + Vector((s * 0.105, 0.03, 0.02)), k + Vector((s * 0.095, -0.02, 0.012)), k + Vector((s * 0.03, -0.012, 0.012)), k], 0.0135, CORD)
        C.tube(f"bow-end{s}", [k, k + Vector((s * 0.03, -0.05, 0.0)), k + Vector((s * 0.05, -0.105, -0.025))], 0.0125, CORD)
    S.sphere("bow-knot", k, (0.027, 0.025, 0.024), CORD)
    bow = ["bow-1", "bow1", "bow-end-1", "bow-end1", "bow-knot"]
    C.tla((k.x + 0.02, CY + half + 0.27, -0.2), 1.12, facing=4, tail=-62)
    kneel()
    bpy.data.objects['tla-body'].rotation_euler.x += 0.24
    print('hands left', [Y.reach(s, k + Vector((s * 0.165, 0.06, 0.07))) for s in (-1, 1)])
    Y.dress(COAT)
    Y.look_down(-10)
    for s in (-1, 1):
        F.blob(f"mitt{s}", bpy.data.objects[f"tla-hand{s}"], (0, -0.012, -0.025), (0.062, 0.05, 0.072), MITT)
    C.mac((CX - half - 0.21, k.y - 0.10, 0.0), 0.44, facing=62, aim_r=(74, 0, 0), aim_l=(74, -14, 0), mood="happy")
    hand = Y.world("mac-hand_r")
    tip = hand + Vector((0.13, 0.01, 0.03))
    C.tube("hook", [hand, hand + Vector((0.06, 0.0, 0.035)), tip, tip + Vector((0.03, 0, -0.03)), tip + Vector((0.005, 0, -0.06))], 0.009, (0.30, 0.33, 0.38))
    x, y = CX - half - 0.42, CY - 0.45                      # the reel is empty: all of the cord lies on the slabs
    for dz in (0.015, 0.165):
        S.cyl(f"reel{dz}", (x, y, dz + 0.01), 0.11, 0.025, (0.62, 0.42, 0.26))
    S.cyl("reel-core", (x, y, 0.1), 0.05, 0.15, (0.75, 0.55, 0.36))
    return T, steps, cross, slabs, cords, bow


if __name__ == "__main__":
    os.makedirs(C.OUT, exist_ok=True)
    T, steps, cross, slabs, cords, bow = build()
    bpy.context.scene.display.light_direction = Vector((-0.35, 0.25, 0.9)).normalized()
    C.shot(NAME, (0.0, -3.0, 4.95), (0.0, 0.42, 0.05), 43)
    if "--draft" in sys.argv:
        sys.exit(0)
    got = exact.layers(C.OUT, NAME, slabs + cords + bow, slabs + cords + bow, slabs + cords + bow,
                       [(["bed"], (CX - N * U / 2, CX + N * U / 2, CY - N * U / 2, CY + N * U / 2))])
    out = {"size_px": [S.W, S.H], "slabs": len(slabs), "pieces": len(cords), "crossings": len(cross), "tour": T,
           "leastSlabSeen": min(got[s]["part_seen"] for s in slabs), "leastPieceSeen": min(got[s]["part_seen"] for s in cords),
           "slabCentres_px": {s: got[s]["centre_px"] for s in slabs}, "pieceCentres_px": {s: got[s]["centre_px"] for s in cords}, "pieceSeen": {s: got[s]["part_seen"] for s in cords}}
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump(out, f, indent=1)
    print(out["leastSlabSeen"], out["leastPieceSeen"], sorted(out["pieceSeen"].items(), key=lambda t: t[1])[:5])
    assert out["leastSlabSeen"] > 0.4 and out["leastPieceSeen"] > 0.7, "every slab and every piece is seen"
    print("ok:blockout", NAME)
