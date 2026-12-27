"""Block-out for the hero of `peg-solitaire`: the English board with 33 hollows and 32 marbles, one of them in the air.

    blender-python lean/art/tools/blockout_peg_solitaire.py OUT_DIR [--draft]
        # OUT_DIR/peg-solitaire.png (1600x1000), -bare.png, -mask.png, -overlay.png (exact.py) and counts.json

A hollow is (row, column) from 0; row 0 is the far row. The marble from (3, 1) is over (3, 2), on its way to the empty hollow (3, 3).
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

NAME, U, CX, CY = "peg-solitaire", 0.255, -0.10, -0.12
STONE, STONE_D, DARK, GLASS, FLOOR = (0.60, 0.58, 0.68), (0.45, 0.43, 0.55), (0.24, 0.22, 0.34), (0.46, 0.62, 0.86), (0.36, 0.35, 0.48)
START, OVER, GOAL = (3, 1), (3, 2), (3, 3)
MR = 0.082


def check_numbers():
    H = [(r, c) for r in range(7) for c in range(7) if 2 <= r <= 4 or 2 <= c <= 4]
    assert [sum(a == r for a, _ in H) for r in range(7)] == [3, 3, 7, 7, 7, 3, 3] and len(H) == 33
    lying = [h for h in H if h not in (GOAL, START)]
    assert OVER in lying and len(lying) + 1 == 32, "with the marble in the air there are 32"
    assert START[0] == OVER[0] == GOAL[0] and GOAL[1] - OVER[1] == OVER[1] - START[1] == 1, "a jump along a row"
    return H, lying


def at(h, z=0.0):
    return Vector((CX + (h[1] - 3) * U, CY + (3 - h[0]) * U, z))


def rim(cy, r0, r1, n=96):
    """The broad flat rim of the fountain, as one ring; its top is at 0."""
    v, f = [], []
    for r, z in ((r0, 0), (r1, 0), (r1, -0.45), (r0, -0.45)):
        v += [(r * math.cos(2 * math.pi * i / n), cy + r * math.sin(2 * math.pi * i / n), z) for i in range(n)]
    for k in range(4):
        f += [(k * n + i, ((k + 1) % 4) * n + i, ((k + 1) % 4) * n + (i + 1) % n, k * n + (i + 1) % n) for i in range(n)]
    return Y.mesh("rim", v, f, STONE)


def build():
    H, lying = check_numbers()
    C.start(False)
    S.box("ground", (0, 1.5, -0.5), (16, 14, 0.1), FLOOR, bevel=0)
    cy, r0 = 3.35, 2.42
    rim(cy, r0, 5.6)
    S.cyl("basin", (0, cy, -0.40), r0 + 0.02, 0.02, STONE_D, verts=96)
    S.cyl("spout", (0.0, cy + 0.2, -0.1), 0.2, 0.7, STONE)
    S.cyl("spout-bowl", (0.0, cy + 0.2, 0.28), 0.55, 0.1, STONE)
    hollows, marbles = [], []
    for h in H:
        n = f"hollow{h[0]}{h[1]}"
        Y.lathe(n, at(h), [(0.0, -0.02), (0.108, -0.02), (0.108, 0.004), (0.0, 0.004)], DARK, 48)
        hollows.append(n)
    for h in lying:
        n = f"marble{h[0]}{h[1]}"
        S.sphere(n, at(h, 0.062), (MR,) * 3, GLASS)
        S.sphere("glint" + n, at(h, 0.062) + Vector((0.026, -0.030, 0.066)), (0.017, 0.013, 0.010), (1.0, 0.93, 0.70))
        marbles.append(n)
    air = at(OVER, 0.262)
    S.sphere("flying", air, (MR,) * 3, GLASS)
    S.sphere("glintflying", air + Vector((0.026, -0.030, 0.066)), (0.017, 0.013, 0.010), (1.0, 0.93, 0.70))
    m = at((0.85, 0.20))
    C.mac((m.x, m.y, 0), 0.5, facing=40, aim_r=(100, 0, 0), aim_l=(26, 22, 0), mood="happy")
    hand = Y.world("mac-hand_r")
    top = air + Vector((0, 0, MR + 0.045))
    C.tube("sucker-arm", [hand, hand + Vector((0.07, -0.05, 0.10)), top + Vector((-0.07, 0.09, 0.13)), top + Vector((0, 0, 0.07)), top], 0.013, (0.34, 0.40, 0.44))
    Y.lathe("sucker", top + Vector((0, 0, -0.045)), [(0.0, 0.0), (0.05, 0.0), (0.038, 0.022), (0.016, 0.045), (0.0, 0.05)], (0.16, 0.50, 0.50))
    C.tla((1.0, 1.22, -0.39), 1.2, facing=-14, tail=-98)
    Y.look_down(6)
    body = bpy.data.objects["tla-body"]
    v, f = [], []                                           # the shawl: a cape round the shoulders with a fringe
    for z, r in ((0.40, 0.265), (0.55, 0.235), (0.66, 0.19), (0.735, 0.13)):
        v += [(r * math.cos(2 * math.pi * i / 40), -0.01 + 0.86 * r * math.sin(2 * math.pi * i / 40), z) for i in range(40)]
    for k in range(3):
        f += [(k * 40 + i, k * 40 + (i + 1) % 40, (k + 1) * 40 + (i + 1) % 40, (k + 1) * 40 + i) for i in range(40)]
    sh = Y.mesh("shawl", v, f, (0.42, 0.29, 0.56), 0.014)
    sh.parent = body
    for i in range(30):
        a = 2 * math.pi * i / 30
        F.rod(f"fringe{i}", body, (0.268 * math.cos(a), -0.01 + 0.23 * math.sin(a), 0.405), (0.275 * math.cos(a), -0.01 + 0.236 * math.sin(a), 0.35), 0.008, 0.005, (0.72, 0.70, 0.74))
    p = at((3.05, 6.0), 0.0) + Vector((0.30, 0.52, 0.24))
    print("hands left", Y.reach(-1, p + Vector((-0.09, 0.05, 0.05))), Y.reach(1, p + Vector((0.09, 0.05, 0.05))))
    a, b = Y.world("tla-hand-1"), Y.world("tla-hand1")
    c = (a + b) / 2 + Vector((0, -0.05, -0.20))
    Y.lathe("pouch", c, [(0.0, 0.0), (0.075, 0.01), (0.105, 0.06), (0.10, 0.11), (0.065, 0.15), (0.085, 0.185), (0.06, 0.18), (0.0, 0.14)], (0.52, 0.35, 0.24))
    C.torus("pouch-cord", c + Vector((0, 0, 0.15)), 0.067, 0.009, (0.85, 0.70, 0.40))
    x, y = 1.62, -0.42                                      # the lantern: warm glass in an iron frame, no flame
    S.box("lantern-foot", (x, y, 0.02), (0.26, 0.26, 0.04), (0.20, 0.19, 0.26), bevel=0.01)
    S.box("lantern-glass", (x, y, 0.19), (0.2, 0.2, 0.3), (1.0, 0.80, 0.36), bevel=0.02)
    for i in range(4):
        S.box(f"lantern-bar{i}", (x + 0.105 * (1 if i % 2 else -1), y + 0.105 * (1 if i > 1 else -1), 0.19), (0.024, 0.024, 0.32), (0.20, 0.19, 0.26), bevel=0.004)
    S.box("lantern-top", (x, y, 0.36), (0.28, 0.28, 0.04), (0.20, 0.19, 0.26), bevel=0.01)
    C.torus("lantern-ring", (x, y, 0.43), 0.06, 0.01, (0.20, 0.19, 0.26), rot=(90, 0, 0))
    return H, lying, hollows, marbles


if __name__ == "__main__":
    os.makedirs(C.OUT, exist_ok=True)
    H, lying, hollows, marbles = build()
    bpy.context.scene.display.light_direction = Vector((0.5, -0.2, 0.85)).normalized()
    C.SKY = (0.26, 0.28, 0.46)
    C.shot(NAME, (0.12, -2.35, 4.75), (0.12, 0.47, 0.0), 42)
    if "--draft" in sys.argv:
        sys.exit(0)
    glints = ["glint" + m for m in marbles]
    every = hollows + marbles + ["flying"]
    got = exact.layers(C.OUT, NAME, every, every + glints + ["glintflying"], every + glints + ["glintflying"])
    out = {"size_px": [S.W, S.H], "hollows": len(hollows), "marblesLying": len(marbles), "marbleInTheAir": {"from": START, "over": OVER, "to": GOAL, "px": got["flying"]["centre_px"]}, "marbles": len(marbles) + 1,
           "empty": [START, GOAL], "leastHollowSeen": min(got[t]["part_seen"] for t in hollows), "leastMarbleSeen": min(got[t]["part_seen"] for t in marbles + ["flying"]),
           "emptySeen": {k: got[k] for k in ("hollow33", "hollow31")}, "marble_px": {t: got[t]["centre_px"] for t in marbles}}
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump(out, f, indent=1)
    print({k: v for k, v in out.items() if "Seen" in k})
    assert out["leastMarbleSeen"] > 0.45 and out["leastHollowSeen"] > 0.1 and got["hollow33"]["part_seen"] > 0.95 and got["hollow31"]["part_seen"] > 0.7
    print("ok:blockout", NAME)
