"""Block-out for the hero of `bricks`: a chest of 5 by 6 cells, filled by five bricks of 1 by 2 by 3 in two strips.

    blender-python lean/art/tools/blockout_bricks.py OUT_DIR [--draft]
        # OUT_DIR/bricks.png (1600x1000), -bare.png, -mask.png, -overlay.png (exact.py) and counts.json

The bricks lie as in lean/figures/bricks-strips.html (`strips(2, 3)` in tools/figures/bricks_lib.lua): two in the far strip of 2 rows, three
turned ones in the near strip of 3 rows. The last one, at the right, is just above its place. The folding ruler beside the chest has five
parts, each as long as a cell.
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
import scene as S  # noqa: E402

NAME, U, CX, CY, TOP = "bricks", 0.25, 0.0, -0.05, 0.34
ROWS, COLS, LIFT = 5, 6, 0.17
RED, RED2, PALE, PALE_D, SHADE, BENCH = (0.74, 0.28, 0.20), (0.86, 0.45, 0.32), (0.88, 0.76, 0.56), (0.72, 0.59, 0.40), (0.70, 0.70, 0.74), (0.55, 0.42, 0.32)


def strips(u, v):
    return [((0, i * v), (u, v)) for i in range(u)] + [((u, i * u), (v, u)) for i in range(v)]


def check_numbers():
    B = strips(2, 3)
    cells = [(p[0] + i, p[1] + j) for p, s in B for i in range(s[0]) for j in range(s[1])]
    assert len(cells) == len(set(cells)) == ROWS * COLS and all(0 <= r < ROWS and 0 <= c < COLS for r, c in cells), "no gap, no overlap, nothing outside"
    assert all(sorted(s) == [2, 3] for _, s in B) and [s for _, s in B] == [(2, 3)] * 2 + [(3, 2)] * 3
    assert all(ROWS % k for k in (2, 3)), "the box is not a multiple of the brick"
    return B


def middle(p, s):
    return CX + (p[1] + s[1] / 2 - COLS / 2) * U, CY + (ROWS / 2 - p[0] - s[0] / 2) * U


def build():
    B = check_numbers()
    C.start(False)
    Y.ground((0.68, 0.64, 0.64))
    wy = 2.35                                               # the arcade: three arches, with the bright courtyard behind them
    S.box("wall", (0, wy + 0.15, 1.5), (10, 0.3, 3.0), (0.80, 0.77, 0.78), bevel=0)
    for i in range(-1, 2):
        x, r = 1.75 * i, 0.66
        pts = [(x - r, 0.02), (x + r, 0.02)] + [(x + r * math.cos(math.pi * k / 24), 0.95 + r * math.sin(math.pi * k / 24)) for k in range(25)]
        Y.front(f"arch{i}", pts, wy - 0.02, wy + 0.02, (0.99, 0.94, 0.76))
    S.box("bench", (CX, CY, 0.17), (3.1, 1.9, 0.14), BENCH, bevel=0.02)
    for s in (-1, 1):
        S.box(f"bench-leg{s}", (CX + s * 1.2, CY, 0.05), (0.16, 1.5, 0.12), BENCH, bevel=0.01)
    w, d, t, z0 = COLS * U, ROWS * U, 0.06, 0.24
    S.box("chest-floor", (CX, CY, z0 + 0.02), (w + 2 * t, d + 2 * t, 0.04), PALE_D, bevel=0.004)
    zf = z0 + 0.04
    lines = []
    for i in range(1, COLS):
        lines.append(S.box(f"line-c{i}", (CX + (i - COLS / 2) * U, CY, zf + 0.001), (0.008, d, 0.004), (0.50, 0.38, 0.25), bevel=0).name)
    for i in range(1, ROWS):
        lines.append(S.box(f"line-r{i}", (CX, CY + (i - ROWS / 2) * U, zf + 0.001), (w, 0.008, 0.004), (0.50, 0.38, 0.25), bevel=0).name)
    for s in (-1, 1):
        S.box(f"chest-x{s}", (CX + s * (w + t) / 2, CY, z0 + (0.04 + U) / 2), (t, d + 2 * t, U + 0.04), PALE, bevel=0.008)
        S.box(f"chest-y{s}", (CX, CY + s * (d + t) / 2, z0 + (0.04 + U) / 2), (w, t, U + 0.04), PALE, bevel=0.008)
    names, g = [], 0.007
    for i, (p, s) in enumerate(B):
        x, y = middle(p, s)
        last = i == len(B) - 1
        z = zf + U / 2 + (LIFT if last else 0)
        S.box(f"brick{i}", (x, y, z), (s[1] * U - 2 * g, s[0] * U - 2 * g, U - 0.01), RED if i < 2 else RED2, bevel=0.012)
        names.append(f"brick{i}")
    ruler, rx, rz = [], CX - w / 2 - t / 2, z0 + 0.04 + U + 0.012
    for i in range(ROWS):                                   # five parts, each as long as a cell, along the side of five
        y = CY + (ROWS / 2 - i - 0.5) * U
        S.box(f"ruler{i}", (rx, y, rz + 0.004 * (i % 2)), (0.05, U - 0.006, 0.014), (0.97, 0.83, 0.30) if i % 2 == 0 else (0.98, 0.96, 0.88), bevel=0.003)
        ruler.append(f"ruler{i}")
    C.tla((rx - 0.16, CY + d / 2 + 0.42, 0), 1.12, facing=14, tail=62)
    Y.dress((0.74, 0.31, 0.24))
    Y.look_down(-10)
    print("hands left", Y.reach(1, (rx + 0.02, CY + d / 2 + 0.0, rz + 0.07)), Y.reach(-1, (rx - 0.42, CY + d / 2 + 0.12, rz + 0.06)))
    x, y = middle(*B[-1])
    C.mac((CX + w / 2 + 0.40, CY + 0.12, 0.24), 0.56, facing=-46, aim_r=(96, 0, 0), aim_l=(20, 16, 0), mood="happy")
    h = Y.world("mac-hand_r")
    top = Vector((x + 0.12, y + 0.20, zf + U + LIFT))
    C.tube("wrist", [h, h + Vector((-0.05, -0.03, 0.10)), top + Vector((0.03, 0.02, 0.14)), top + Vector((0, 0, 0.06))], 0.016, (0.36, 0.40, 0.45))
    S.box("wrist-joint", top + Vector((0, 0, 0.03)), (0.13, 0.13, 0.06), (0.16, 0.50, 0.50), bevel=0.01)
    Y.plants([(2.15, 1.45, 0.18, 11)])
    return B, names, ruler, lines


if __name__ == "__main__":
    os.makedirs(C.OUT, exist_ok=True)
    B, names, ruler, lines = build()
    bpy.context.scene.display.light_direction = Vector((-0.45, -0.5, 0.8)).normalized()
    C.shot(NAME, (0.05, -2.75, 4.35), (0.05, 0.40, 0.34), 41)
    if "--draft" in sys.argv:
        sys.exit(0)
    laid = names[:-1]
    # the last brick hangs from the arm; it is exact too, so it is in the overlay
    got = exact.layers(C.OUT, NAME, names + ruler, names + ruler + lines, names + ruler + lines,
                       [(["chest-x-1", "chest-x1", "chest-y-1", "chest-y1", "chest-floor"], (CX - COLS * U / 2 - 0.03, CX + COLS * U / 2 + 0.03, CY - ROWS * U / 2 - 0.03, CY + ROWS * U / 2 + 0.03))])
    out = {"size_px": [S.W, S.H], "chest": [1, ROWS, COLS], "brick": [1, 2, 3], "bricks": [{"at": p, "rowsByColumns": s, "laid": f"brick{i}" in laid, "px": got[f"brick{i}"]["centre_px"], "part_seen": got[f"brick{i}"]["part_seen"]} for i, (p, s) in enumerate(B)],
           "partsOfTheRuler": len(ruler), "leastRulerSeen": min(got[r]["part_seen"] for r in ruler)}
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump(out, f, indent=1)
    print([b["part_seen"] for b in out["bricks"]], out["leastRulerSeen"])
    assert min(b["part_seen"] for b in out["bricks"]) > 0.55 and out["leastRulerSeen"] > 0.35
    print("ok:blockout", NAME)
