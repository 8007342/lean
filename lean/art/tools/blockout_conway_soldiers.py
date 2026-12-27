"""Block-out for the hero of `conway-soldiers`: a real position of the game, with one peg on row 4 and row 5 empty.

    blender-python lean/art/tools/blockout_conway_soldiers.py OUT_DIR [--draft]
        # OUT_DIR/conway-soldiers.png (1600x1000), -bare.png, -mask.png, -overlay.png (exact.py) and counts.json

The 20 pegs and the 19 moves are read from lean/LeanBoard/Soldiers/Moves.lean and played here, with more pegs in the army on tiles that the
game does not touch. So the picture shows a position that one can reach: the rest of the army, the peg on (0, 4), and 19 pegs in the tray.
A tile is (x, y) as on the page: y = 0 is the first row behind the rope, on our side; y = 1 to 5 are the rows on the other side.
The tone of a tile is its weight for the goal (0, 5): the nearer to it, the darker.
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

NAME, U, X0, X1, Y0, Y1, CX, CY = "conway-soldiers", 0.235, -5, 5, -3, 5, -0.22, 0.10
PALE, BLUE, OAK, ROPE, BED = (0.93, 0.93, 0.90), (0.16, 0.34, 0.58), (0.78, 0.50, 0.24), (0.80, 0.66, 0.42), (0.52, 0.42, 0.34)
GOAL = (0, 5)
PEG = [(0.0, 0.0), (0.070, 0.0), (0.074, 0.012), (0.050, 0.024), (0.036, 0.038), (0.034, 0.052), (0.048, 0.060), (0.058, 0.076), (0.054, 0.096), (0.034, 0.110), (0.0, 0.114)]


def position():
    src = open(os.path.join(HERE, "../../LeanBoard/Soldiers/Moves.lean")).read()
    army = {(int(a), int(b)) for a, b in re.findall(r"\((-?\d+), (-?\d+)\)", re.search(r"def twenty [^{]*\{([^}]*)\}", src).group(1))}
    moves = [tuple(map(int, m)) for m in re.findall(r"\((-?\d+), (-?\d+), (-?\d+), (-?\d+)\)", re.search(r"def nineteenMoves [^\[]*\[([^\]]*)\]", src).group(1))]
    assert len(army) == 20 and len(moves) == 19 and all(y <= 0 for _, y in army)
    used = army | {(x + k * a, y + k * b) for x, y, a, b in moves for k in range(3)}
    rest = {(x, y) for x in range(X0, X1 + 1) for y in range(Y0, 1)} - used
    pegs = army | rest
    for x, y, a, b in moves:
        s, o, t = (x, y), (x + a, y + b), (x + 2 * a, y + 2 * b)
        assert abs(a) + abs(b) == 1 and s in pegs and o in pegs and t not in pegs, "every jump is allowed"
        pegs = pegs - {s, o} | {t}
    assert pegs == rest | {(0, 4)}, "one peg on row 4, the others behind the rope"
    assert not any(y == 5 for _, y in pegs) and len(pegs) == len(army) + len(rest) - 19
    return sorted(pegs), rest, moves


def at(x, y, z=0.0):
    return Vector((CX + x * U, CY + (y - 1) * U, z))


def build():
    pegs, rest, moves = position()
    C.start(False)
    Y.ground((0.80, 0.77, 0.70))
    Y.wall(2.75, (0.90, 0.88, 0.82), (0.36, 0.50, 0.64))
    Y.plants([(-2.15, 1.35, 0.18, 11), (-1.2, 1.95, 0.15, 9), (2.2, 1.6, 0.18, 11)])
    a, b = at(X0 - 0.5, Y0 - 0.5), at(X1 + 0.5, Y1 + 0.5)
    k = 0.06
    S.box("bed", ((a.x + b.x) / 2, (a.y + b.y) / 2, 0.01), (b.x - a.x + 2 * k, b.y - a.y + 2 * k, 0.02), BED, bevel=0.005)
    phi = (math.sqrt(5) - 1) / 2
    tiles = []
    for x in range(X0, X1 + 1):
        for y in range(Y0, Y1 + 1):
            w = phi ** (0.55 * (abs(x - GOAL[0]) + abs(y - GOAL[1])))
            p = at(x, y)
            S.box(f"tile{x},{y}", (p.x, p.y, 0.025), (U - 0.014, U - 0.014, 0.05), tuple(round(m + (n - m) * w, 3) for m, n in zip(PALE, BLUE)), bevel=0.006)
            tiles.append(f"tile{x},{y}")
    names = []
    for x, y in pegs:
        Y.lathe(f"peg{x},{y}", at(x, y, 0.05), PEG, OAK)
        names.append(f"peg{x},{y}")
    y = (at(0, 0).y + at(0, 1).y) / 2                       # the rope lies between the rows 0 and 1
    for s, x in ((-1, a.x - 0.11), (1, b.x + 0.11)):
        S.cyl(f"rope-post{s}", (x, y, 0.09), 0.035, 0.18, BED)
    S.capsule("rope", (a.x - 0.11, y, 0.075), (b.x + 0.11, y, 0.075), 0.011, ROPE)
    tx, ty = b.x + 0.50, at(0, -1).y                        # the tray with the 19 pegs that the game has cost
    S.box("tray", (tx, ty, 0.02), (0.68, 0.56, 0.04), (0.62, 0.42, 0.24), bevel=0.01)
    for s in (-1, 1):
        S.box(f"tray-x{s}", (tx + s * 0.34, ty, 0.05), (0.03, 0.59, 0.1), (0.62, 0.42, 0.24), bevel=0.008)
        S.box(f"tray-y{s}", (tx, ty + s * 0.28, 0.05), (0.7, 0.03, 0.1), (0.62, 0.42, 0.24), bevel=0.008)
    lost = []
    for i in range(len(moves)):
        Y.lathe(f"lost{i}", (tx - 0.25 + 0.125 * (i % 5), ty + 0.19 - 0.127 * (i // 5), 0.04), [(0.85 * r, 0.85 * h) for r, h in PEG], OAK)
        lost.append(f"lost{i}")
    C.tla((at(2.55, 0).x, b.y + 0.22, 0), 1.0, facing=-24, tail=-92)
    Y.dress((0.24, 0.42, 0.62))
    body = bpy.data.objects["tla-body"]
    for i in range(4):
        F.blob(f"button{i}", body, (0, -0.205 + 0.035 * i, 0.34 + 0.095 * i), (0.021, 0.012, 0.021), (0.62, 0.40, 0.22))
    goal = at(*GOAL, 0.05)
    print("hands left", Y.reach(-1, goal + Vector((0.27, 0.16, 0.36))), Y.reach(1, Y.world("tla-body") + Vector((0.42, -0.22, 0.52))))
    hand = Y.world("tla-hand1")
    S.capsule("plan", hand + Vector((-0.13, -0.05, -0.02)), hand + Vector((0.17, 0.03, 0.05)), 0.036, (0.95, 0.91, 0.80))
    Y.look_down(10)
    C.mac((a.x - 0.36, at(0, 1).y - 0.02, 0), 0.5, facing=38, aim_r=(70, 0, 0), aim_l=(20, 16, 0), mood="puzzled")
    h = Y.world("mac-hand_r")
    for s in (-1, 1):
        C.tube(f"grip{s}", [h, h + Vector((0.05, s * 0.04, 0.005)), h + Vector((0.11, s * 0.02, 0))], 0.013, (0.35, 0.40, 0.46))
    return pegs, tiles, names, lost


if __name__ == "__main__":
    os.makedirs(C.OUT, exist_ok=True)
    pegs, tiles, names, lost = build()
    bpy.context.scene.display.light_direction = Vector((-0.5, 0.1, 0.8)).normalized()
    C.shot(NAME, (0.14, -2.75, 5.05), (0.14, 0.42, 0.05), 42)
    if "--draft" in sys.argv:
        sys.exit(0)
    every = tiles + names + lost
    a, b, t = at(X0 - 0.5, Y0 - 0.5), at(X1 + 0.5, Y1 + 0.5), bpy.data.objects["tray"].location
    got = exact.layers(C.OUT, NAME, every, every + ["rope"], every + ["rope"],
                       [(["bed"], (a.x, b.x, a.y, b.y)), exact.round_own_middle("rope-post-1"), exact.round_own_middle("rope-post1"),
                        (["tray", "tray-x-1", "tray-x1", "tray-y-1", "tray-y1"], (t.x - 0.32, t.x + 0.32, t.y - 0.26, t.y + 0.26))])
    out = {"size_px": [S.W, S.H], "tiles": len(tiles), "pegsOnTheBed": pegs, "behindTheRope": sum(y <= 0 for _, y in pegs), "beyondTheRope": [p for p in pegs if p[1] > 0], "onRowFive": 0, "inTheTray": len(lost),
           "leastTileSeen": min(got[t]["part_seen"] for t in tiles), "leastPegSeen": min(got[t]["part_seen"] for t in names), "leastTrayPegSeen": min(got[t]["part_seen"] for t in lost),
           "goal": got["tile0,5"], "peg_px": {t: got[t]["centre_px"] for t in names}}
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump(out, f, indent=1)
    print({k: v for k, v in out.items() if k.startswith("least") or k == "goal"}, out["behindTheRope"])
    assert got["tile0,5"]["part_seen"] > 0.75 and all(got[f"tile{x},5"]["part_seen"] > 0.5 for x in range(X0, X1 + 1)), "row 5 is seen, and empty"
    assert out["leastPegSeen"] > 0.6 and out["leastTrayPegSeen"] > 0.4 and out["leastTileSeen"] > 0.15
    print("ok:blockout", NAME)
