"""Block-out for the hero of `bar-tiling`: a sunken board of 6 by 6 stones in four shades, eight bars, and a ninth that does not fit.

    blender-python lean/art/tools/blockout_bar_tiling.py OUT_DIR
        # OUT_DIR/bar-tiling.png (1600x1000), -bare.png, -mask.png, -overlay.png (exact.py) and counts.json

The shades are those of the drawing on the page (tools/figures/bar-tiling-colours.lua): row r, column c has shade (r + c) mod 4, and the
shades are there 9, 10, 9 and 8 times. Row 0 is the far row, column 0 is on the left, as on the page.
The eight bars go round like a pinwheel. Four stones in the middle stay free, and the script tries every place: no ninth bar fits.
The tally frame has a bead for each stone: 9, 10, 9 and 8. In each row 8 beads are moved to the left, one for each bar. So the beads that are
left, 1, 2, 1 and 0, are the free stones. The bars are narrower than the stones, so one sees on both sides which shades a bar covers.
"""
import json
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import bpy  # noqa: E402
from bpy_extras.object_utils import world_to_camera_view  # noqa: E402
from mathutils import Matrix, Vector  # noqa: E402
import blockout_classics as C  # noqa: E402
import exact  # noqa: E402
import figures as F  # noqa: E402
import scene as S  # noqa: E402

NAME, N, K = "bar-tiling", 6, 4
# (row, column, lies flat): the first square of each bar
BARS = [(0, 0, True), (1, 0, True), (0, 4, False), (0, 5, False), (4, 2, True), (5, 2, True), (2, 0, False), (2, 1, False)]
SHADE = [(0.35, 0.17, 0.42), (0.80, 0.77, 0.86), (0.62, 0.42, 0.62), (0.93, 0.80, 0.60)]      # plum, lilac grey, mauve, sandstone
OAK, OAK_D, PIT = (0.80, 0.47, 0.17), (0.50, 0.30, 0.15), (0.40, 0.31, 0.29)
SANDY, WALL, WALL_D, KERB = (0.87, 0.74, 0.55), (0.94, 0.84, 0.68), (0.8, 0.52, 0.36), (0.76, 0.62, 0.45)
IRON, APRON = (0.34, 0.36, 0.40), (0.50, 0.33, 0.21)
U, CX, CY = 0.335, -0.52, 0.16                              # one stone; the middle of the board
DEEP, TOP = 0.10, -0.10                                     # the board lies a hand deep
BAR_W, BAR_H = 0.15, 0.055


def cells(r, c, flat):
    return [(r, c + i) if flat else (r + i, c) for i in range(K)]


def on_board(sq):
    return all(0 <= r < N and 0 <= c < N for r, c in sq)


def shade(r, c):
    return (r + c) % 4


def check_numbers():
    count = [sum(shade(r, c) == i for r in range(N) for c in range(N)) for i in range(4)]
    assert count == [9, 10, 9, 8], count
    for r in range(N):                                      # in every row and column the shades follow each other
        for c in range(N - 1):
            assert (shade(r, c) + 1) % 4 == shade(r, c + 1) and (shade(c, r) + 1) % 4 == shade(c + 1, r)
    covered = [q for b in BARS for q in cells(*b)]
    assert all(on_board(cells(*b)) for b in BARS), "every bar lies wholly on the board"
    assert len(covered) == len(set(covered)) == 32, "no two bars overlap"
    assert all(sorted(shade(*q) for q in cells(*b)) == [0, 1, 2, 3] for b in BARS), "one stone of each shade"
    free = [(r, c) for r in range(N) for c in range(N) if (r, c) not in covered]
    fits = [(r, c, f) for r in range(N) for c in range(N) for f in (True, False) if on_board(cells(r, c, f)) and not set(cells(r, c, f)) & set(covered)]
    assert len(free) == 4 and not fits, "some stones are free, and no bar fits"
    left = [sum(shade(*q) == i for q in free) for i in range(4)]
    assert left == [n - len(BARS) for n in count] == [1, 2, 1, 0], left
    return count, free, left


def at(r, c, z=TOP):
    return Vector((CX + (c - (N - 1) / 2) * U, CY + ((N - 1) / 2 - r) * U, z))


def bar(name, loc, flat):
    return S.box(name, loc, (K * U - 0.05, BAR_W, BAR_H) if flat else (BAR_W, K * U - 0.05, BAR_H), OAK, bevel=0.01)


def board():
    for r in range(N):
        for c in range(N):
            p = at(r, c)
            S.box(f"stone{r}{c}", (p.x, p.y, TOP - 0.03), (U - 0.014, U - 0.014, 0.06), SHADE[shade(r, c)], bevel=0.008)
    for i, (r, c, f) in enumerate(BARS):
        q = cells(r, c, f)
        bar(f"bar{i}", (at(*q[0]) + at(*q[-1])) / 2 + Vector((0, 0, BAR_H / 2)), f)


# ---------------------------------------------------------------- the courtyard, with the hole for the board
def yard():
    h, m = N * U / 2, 0.13                                  # half the board; the free strip round it, so that no kerb hides a stone
    x0, x1, y0, y1 = CX - h - m, CX + h + m, CY - h - m, CY + h + m
    me = bpy.data.meshes.new("ground")                      # one piece, with a square hole: no seams for a painter to follow
    me.from_pydata([(-7, -4, 0), (7, -4, 0), (7, 7, 0), (-7, 7, 0), (x0, y0, 0), (x1, y0, 0), (x1, y1, 0), (x0, y1, 0)], [],
                   [(0, 1, 5, 4), (1, 2, 6, 5), (2, 3, 7, 6), (3, 0, 4, 7)])
    o = bpy.data.objects.new("ground", me)
    bpy.context.scene.collection.objects.link(o)
    S._finish(o, "ground", SANDY, smooth=False)
    t = o.modifiers.new("t", "SOLIDIFY")                    # closed, or its shadow leaks light
    t.thickness, t.offset = 0.3, -1
    S.box("pit", (CX, CY, TOP - 0.08), (x1 - x0, y1 - y0, 0.06), PIT, bevel=0)
    k = 0.085
    for n, (a, b, c, d) in enumerate(((x0 - k, x0, y0 - k, y1 + k), (x1, x1 + k, y0 - k, y1 + k), (x0, x1, y0 - k, y0), (x0, x1, y1, y1 + k))):
        S.box(f"kerb{n}", ((a + b) / 2, (c + d) / 2, -0.085), (b - a, d - c, 0.2), KERB, bevel=0.012)
    wy = 2.75
    S.box("wall", (0, wy, 0.55), (9, 0.18, 1.1), WALL, bevel=0.02)
    S.box("wall-foot", (0, wy - 0.02, 0.09), (9, 0.2, 0.18), WALL_D, bevel=0.01)
    for i, (x, y, r, n) in enumerate(((-2.35, 1.75, 0.18, 11), (0.38, 2.4, 0.14, 9), (2.35, 2.25, 0.18, 11), (-1.75, 2.35, 0.14, 9))):
        S.pot(f"pot{i}", x, y, 0, r, r * 1.35)
        z = r * 1.3
        for j in range(n):
            a = 2 * math.pi * j / n
            u, v, w = math.cos(a), math.sin(a), 0.8 + 0.2 * (j % 3)
            C.tube(f"lf{i}{j}", [(x, y, z), (x + 0.75 * r * u, y + 0.75 * r * v, z + 1.1 * r * w), (x + 1.75 * r * u, y + 1.75 * r * v, z + r * w)], 0.2 * r, C.GREEN if j % 2 else C.GREEN_D, [0.6, 1, 0.2])


def tally(centre, turn, tilt, count):
    """The frame with four rods. It leans on two legs, so that both he and we look at it. Returns the names of the beads and of the rods."""
    M = Matrix.Translation(centre) @ Matrix.Rotation(math.radians(turn), 4, "Z") @ Matrix.Rotation(math.radians(tilt), 4, "X")
    W, H, R, gap = 0.80, 0.50, 0.027, 0.115                 # in its own plane: x to the right, y up

    def put(o):
        bpy.context.view_layer.update()
        o.matrix_world = M @ o.matrix_world
        return o

    for s in (-1, 1):
        put(S.box(f"frame-side{s}", (s * W / 2, 0, 0), (0.045, H + 0.045, 0.05), OAK_D, bevel=0.01))
        put(S.box(f"frame-rail{s}", (0, s * H / 2, 0), (W, 0.045, 0.05), OAK_D, bevel=0.01))
        a = M @ Vector((s * W * 0.42, H * 0.42, -0.02))
        S.capsule(f"frame-leg{s}", a, (a.x + s * 0.02, a.y + 0.2, 0.0), 0.017, OAK_D)
    beads, rods = [], []
    for i, n in enumerate(count):
        y = (1.5 - i) * gap
        put(S.capsule(f"rod{i}", (-W / 2 + 0.02, y, 0), (W / 2 - 0.02, y, 0), 0.006, IRON))
        rods.append(f"rod{i}")
        for k in range(n):
            moved = k < len(BARS)
            x = -W / 2 + 0.055 + 2 * R * k if moved else W / 2 - 0.055 - 2 * R * (n - 1 - k)
            put(S.sphere(f"bead{i}-{k}", (x, y, 0), (R * 0.96, R * 1.5, R * 1.3), SHADE[i]))
            beads.append(f"bead{i}-{k}")
    return beads, rods


def apron():
    """A mason's apron: a bib and a skirt over the front of the tunic, with a pocket and a band round the neck."""
    body = bpy.data.objects["tla-body"]
    rows, v, f = 10, [], []
    rad = lambda z: 0.25 + (0.13 - 0.25) * (z - 0.22) / 0.5 + 0.016
    for j in range(rows + 1):
        z = 0.262 + 0.4 * j / rows
        w = 68 if z < 0.5 else 68 - 30 * (z - 0.5) / 0.16
        for i in range(17):
            a = math.radians(-90 + w * (i - 8) / 8)
            v.append((rad(z) * math.cos(a), -0.01 + 0.85 * rad(z) * math.sin(a), z))
    for j in range(rows):
        for i in range(16):
            p = 17 * j + i
            f.append((p, p + 1, p + 18, p + 17))
    me = bpy.data.meshes.new("tla-apron")
    me.from_pydata(v, [], f)
    o = bpy.data.objects.new("apron", me)
    bpy.context.scene.collection.objects.link(o)
    S._finish(o, "apron", APRON)
    m = o.modifiers.new("t", "SOLIDIFY")
    m.thickness = 0.014
    o.parent = body
    t = F.rbox("apron-pocket", body, (0, -0.215, 0.38), (0.075, 0.012, 0.045), 0.01, (0.62, 0.43, 0.28))
    t.rotation_euler = (math.radians(-12), 0, 0)
    for s in (-1, 1):
        F.rod(f"apron-strap{s}", body, (s * 0.075, -0.135, 0.65), (s * 0.095, -0.03, 0.73), 0.013, 0.013, APRON)


def fork(hand, bar_at):
    """The flat lifting fork on his right arm: a shaft from the hand, a cross bar and two flat tines under the bar."""
    z = bar_at.z - BAR_H / 2 - 0.012
    S.capsule("fork-shaft", hand + Vector((0, 0, -0.03)), (hand.x, hand.y, z), 0.016, IRON)
    S.cyl("fork-cuff", (hand.x, hand.y, hand.z + 0.02), 0.026, 0.05, F.TEAL)
    S.box("fork-cross", (hand.x, hand.y, z), (0.36, 0.04, 0.024), IRON, bevel=0.006)
    for s in (-1, 1):
        S.box(f"fork-tine{s}", (hand.x + s * 0.16, (hand.y + bar_at.y - 0.11) / 2, z), (0.05, abs(hand.y - bar_at.y) + 0.11, 0.018), IRON, bevel=0.004)


def world(name):
    bpy.context.view_layer.update()
    return bpy.data.objects[name].matrix_world.translation.copy()


def build():
    count, free, left = check_numbers()
    C.start(False)
    yard()
    board()
    far = CY + N * U / 2
    C.mac((CX + 0.16, far + 0.40, 0), 0.5, facing=-6, aim_r=(96, 0, 58), aim_l=(30, 22, 0), mood="puzzled")
    hand = world("mac-hand_r")
    ninth = Vector((hand.x, far - U / 2, 1.19))             # over the far row of the board
    bar("ninth", ninth, True)
    fork(hand, ninth)
    beads, rods = tally(Vector((1.27, 0.47, 0.29)), -8, 40, count)
    C.tla((1.36, 0.98, 0), 1.16, facing=-16, aim_r=(46, 4, 0), aim_l=(40, 0, 0), tail=-52, head_tilt=4)
    bpy.data.objects["tla-head"].rotation_euler.x += math.radians(13)      # he looks down at the frame
    apron()
    return count, free, left, beads, rods


if __name__ == "__main__":
    os.makedirs(C.OUT, exist_ok=True)
    count, free, left, beads, rods = build()
    bpy.context.scene.display.light_direction = Vector((-0.55, -0.12, 0.82)).normalized()
    C.shot(NAME, (0.0, -3.75, 4.35), (0.0, 0.50, 0.05), 44)
    cam = bpy.context.scene.camera

    def px(p):
        v = world_to_camera_view(bpy.context.scene, cam, p)
        return [round(v.x * S.W, 1), round((1 - v.y) * S.H, 1)]

    stones, bars = [f"stone{r}{c}" for r in range(N) for c in range(N)], [f"bar{i}" for i in range(len(BARS))]
    if "--draft" in sys.argv:
        sys.exit(0)
    exactly = stones + bars + ["ninth"] + beads
    got = exact.layers(C.OUT, NAME, exactly, exactly, stones + bars + beads)
    h = U / 2
    out = {"size_px": [S.W, S.H], "stonesOfEachShade": count, "bars": len(BARS), "freeStones": free, "freeOfEachShade": left,
           "beadsOfEachRow": count, "beadsMoved": len(BARS),
           "board_px": [px(at(0, 0) + Vector((-h, h, 0))), px(at(0, 5) + Vector((h, h, 0))), px(at(5, 5) + Vector((h, -h, 0))), px(at(5, 0) + Vector((-h, -h, 0)))],
           "stones": [{"row": r, "column": c, "shade": shade(r, c), "free": (r, c) in free, "px": px(at(r, c)), "part_seen": got[f"stone{r}{c}"]["part_seen"]} for r in range(N) for c in range(N)],
           "barsOnTheBoard": [{"squares": cells(*b), "flat": b[2], "part_seen": got[f"bar{i}"]["part_seen"]} for i, b in enumerate(BARS)],
           "ninth": got["ninth"], "leastBeadSeen": min(got[b]["part_seen"] for b in beads), "smallestBead_px": min(got[b]["pixels"] for b in beads)}
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump(out, f, indent=1)
    print(json.dumps({k: v["part_seen"] for k, v in got.items() if not k.startswith("bead")}), out["leastBeadSeen"], out["smallestBead_px"])
    assert all(got[f"stone{r}{c}"]["part_seen"] > 0.9 for r, c in free), "the free stones are seen whole"
    assert all(got[t]["part_seen"] > 0.33 for t in stones), "every stone is seen beside its bar"
    assert all(got[t]["part_seen"] > 0.9 for t in bars + ["ninth"]), "every bar is seen"
    assert out["leastBeadSeen"] > 0.6, "every bead is seen"
    print("ok:blockout", NAME)
