"""Block-out for the hero of `l-tiles`: the terrace of 8 by 8 without square (2, 5), and the 21 slabs of lean/figures/l-tiles-eight.html.

    blender-python lean/art/tools/blockout_l_tiles.py OUT_DIR [--draft]
        # OUT_DIR/l-tiles.png (1600x1000), -bare.png, -mask.png, -overlay.png (exact.py) and counts.json

The covering is made here in the same way as in tools/figures/ltiles_lib.lua (cut into quarters, one slab in the middle, and so on), and then
compared with the list of slabs that stands in the published drawing. Row 0 is the far row, column 0 is on the left.
20 slabs lie. The last one, on the left edge, is in the clamp of Mācron, turned a little, over its empty place.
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

NAME, N, U, CX, CY, HOLE = "l-tiles", 8, 0.222, -0.10, 0.0, (2, 5)
THICK, GAP = 0.05, 0.007
TONES = [(0.80, 0.43, 0.27), (0.90, 0.60, 0.40), (0.90, 0.76, 0.46)]                  # terracotta, light terracotta, sand yellow
MIDDLE, DAMP, KERB, SAND = (0.52, 0.22, 0.14), (0.42, 0.33, 0.24), (0.72, 0.64, 0.52), (0.86, 0.78, 0.60)
IRON = (0.34, 0.36, 0.40)


def block(r, c):
    return [(r, c), (r, c + 1), (r + 1, c), (r + 1, c + 1)]


def quarters(k, hole, r=0, c=0):
    """[(r, c, d)]: the block of two by two at (r, c) without its square number d."""
    if k == 1:
        return []
    h = k // 2
    mid, d = block(r + h - 1, c + h - 1), 2 * (hole[0] >= r + h) + (hole[1] >= c + h)
    out = [(r + h - 1, c + h - 1, d)]
    for i in range(4):
        out += quarters(h, hole if i == d else mid[i], r + (h if i > 1 else 0), c + (h if i % 2 else 0))
    return out


def squares(t):
    return [s for i, s in enumerate(block(t[0], t[1])) if i != t[2]]


def check_numbers():
    T = quarters(N, HOLE)
    seen = [s for t in T for s in squares(t)]
    assert len(T) == 21 and len(seen) == len(set(seen)) == 63 and HOLE not in seen and all(0 <= a < N and 0 <= b < N for a, b in seen)
    page = open(os.path.join(HERE, "../../figures/l-tiles-eight.html")).read()
    said = re.search(r"The tiles: ([^\"<]*?)\.", page).group(1)
    theirs = {frozenset((int(a), int(b)) for a, b in re.findall(r"\((\d), (\d)\)", part)) for part in said.split(";")}
    assert theirs == {frozenset(squares(t)) for t in T}, "the same 21 slabs as on the page"
    last = [i for i, t in enumerate(T) if min(b for _, b in squares(t)) == 0 and {a for a, _ in squares(t)} <= {3, 4, 5}]
    assert last, "a slab on the left edge"
    return T, last[0]


def tones(T):
    """Slabs that touch get different tones; the slab in the middle has its own."""
    own = {s: i for i, t in enumerate(T) for s in squares(t)}
    touch = {i: set() for i in range(len(T))}
    for (r, c), i in own.items():
        for s in ((r + 1, c), (r, c + 1)):
            if s in own and own[s] != i:
                touch[i].add(own[s])
                touch[own[s]].add(i)
    col = {0: 9}

    def go(i):
        if i == len(T):
            return True
        for k in range(3):
            if all(col.get(j) != k for j in touch[i]):
                col[i] = k
                if go(i + 1):
                    return True
                del col[i]
        return False
    assert go(1)
    return col


def outline(d):
    """The L in units, round the middle of its block, against the clock."""
    g = GAP / U
    a, b = 1 - g, g if False else -g
    p = [(-a, -a), (a, -a), (a, -b if False else -g), (-g, -g), (-g, a), (-a, a)]      # without the upper right square (d = 1)
    turn = {1: 0, 0: 90, 2: 180, 3: 270}[d]
    w = math.radians(turn)
    return [(x * math.cos(w) - y * math.sin(w), x * math.sin(w) + y * math.cos(w)) for x, y in p]


def corner(r, c):
    return CX + (c - N / 2) * U, CY + (N / 2 - r) * U


def tile(name, t, z, color, turn=0.0, shift=(0, 0)):
    x, y = corner(t[0] + 1, t[1] + 1)                       # the middle of the block
    w = math.radians(turn)
    pts = [(x + shift[0] + U * (a * math.cos(w) - b * math.sin(w)), y + shift[1] + U * (a * math.sin(w) + b * math.cos(w))) for a, b in outline(t[2])]
    for s in squares(t) if not turn else []:                # the drawn outline is really over its three squares, and not over the fourth
        assert inside((s[1] + 0.5, s[0] + 0.5), t)
    return Y.prism(name, pts, z, z + THICK, color)


def inside(p, t):
    gone = block(t[0], t[1])[t[2]]
    x, y = p[0] - t[1] - 1, t[0] + 1 - p[1]                 # in units, from the middle of the block
    poly, hit = outline(t[2]), False
    gx, gy = gone[1] + 0.5 - t[1] - 1, t[0] + 1 - gone[0] - 0.5

    def has(x, y):
        odd = False
        for (a, b), (c, d) in zip(poly, poly[1:] + poly[:1]):
            if (b > y) != (d > y) and x < a + (y - b) * (c - a) / (d - b):
                odd = not odd
        return odd
    hit = has(x, y)
    return hit and not has(gx, gy)


def build():
    T, last = check_numbers()
    col = tones(T)
    C.start(False)
    half = N * U / 2
    Y.ground(SAND)
    Y.wall(2.75, (0.95, 0.88, 0.74), (0.80, 0.50, 0.34))
    Y.plants([(-2.05, 1.35, 0.18, 11), (-1.15, 2.05, 0.15, 9), (2.05, 1.55, 0.18, 11)])
    S.box("bed", (CX, CY, 0.006), (2 * half, 2 * half, 0.012), DAMP, bevel=0)
    k = 0.07
    for n, (x, y, w, d) in enumerate(((-half - k / 2, 0, k, 2 * half + 2 * k), (half + k / 2, 0, k, 2 * half + 2 * k), (0, half + k / 2, 2 * half, k), (0, -half - k / 2, 2 * half, k))):
        S.box(f"kerb{n}", (CX + x, CY + y, 0.03), (w, d, 0.06), KERB, bevel=0.01)
    names = []
    for i, t in enumerate(T):
        color = MIDDLE if i == 0 else TONES[col[i]]
        names.append(f"tile{i}")
        if i != last:
            tile(f"tile{i}", t, 0.012, color)
    C.mac((CX - half - 0.34, CY + 0.10, 0), 0.52, facing=48, aim_r=(98, 0, 0), aim_l=(24, 20, 0), mood="happy")
    hand = Y.world("mac-hand_r")
    x, y = corner(T[last][0] + 1, T[last][1] + 1)
    lx, ly = hand.x + 0.27, hand.y - 0.10
    z = hand.z - 0.06
    tile(f"tile{last}", T[last], z, TONES[col[last]], turn=24, shift=(lx - x, ly - y))
    S.box("clamp", (hand.x + 0.05, hand.y - 0.015, hand.z + 0.02), (0.14, 0.08, 0.018), IRON, rot=(0, 0, -20), bevel=0.004)
    S.box("clamp-low", (hand.x + 0.05, hand.y - 0.015, hand.z - 0.075), (0.14, 0.08, 0.014), IRON, rot=(0, 0, -20), bevel=0.004)
    hx, hy = corner(HOLE[0] + 0.5, HOLE[1] + 0.5)
    r = 0.098                                               # the pot stands wholly on its square
    assert r < U / 2 - 0.01
    S.pot("the-pot", hx, hy, 0.012, r, 0.235)
    for j in range(9):
        a = 2 * math.pi * j / 9
        u, v = math.cos(a), math.sin(a)
        C.tube(f"sprout{j}", [(hx, hy, 0.235), (hx + 0.035 * u, hy + 0.035 * v, 0.325), (hx + 0.085 * u, hy + 0.085 * v, 0.355)], 0.02, C.GREEN if j % 2 else C.GREEN_D, [0.6, 1, 0.3])
    C.torus("carrier", (hx, hy, 0.205), r + 0.006, 0.013, (0.55, 0.36, 0.20))            # a wooden ring with two handles, to carry the pot
    C.tla((hx, CY + half + 0.16, 0), 1.16, facing=0, tail=100)
    bpy.data.objects["tla-body"].rotation_euler.x += math.radians(22)
    Y.apron((0.86, 0.74, 0.50), (0.92, 0.82, 0.62), hem=(0.78, 0.42, 0.26))
    Y.look_down(-14)
    print("hands left", [Y.reach(s, (hx + s * 0.13, hy + 0.36, 0.33)) for s in (-1, 1)])
    for s in (-1, 1):
        S.capsule(f"handle{s}", (hx + s * (r - 0.01), hy + 0.03, 0.205), Y.world(f"tla-hand{s}") + Vector((0, 0.02, -0.03)), 0.014, (0.55, 0.36, 0.20))
    holding = ["the-pot", "carrier"] + [o.name for o in bpy.data.objects if o.name.startswith(("sprout", "the-pot-"))] + ["handle-1", "handle1"]
    for s in (-1, 1):                                       # his hands and forearms stay objects of their own, for they stand in front of the slabs
        arm = [o for o in bpy.data.objects if o.name.startswith((f"tla-palm{s}", f"tla-finger{s}", f"tla-forearm{s}"))]
        assert len(arm) >= 2, arm
        bpy.ops.object.select_all(action="DESELECT")
        for o in arm:
            o.select_set(True)
        bpy.context.view_layer.objects.active = arm[0]
        bpy.ops.object.convert(target="MESH")
        bpy.ops.object.join()
        bpy.context.view_layer.objects.active.name = f"holding{s}"
        holding.append(f"holding{s}")
    return T, last, names, holding


if __name__ == "__main__":
    os.makedirs(C.OUT, exist_ok=True)
    T, last, names, holding = build()
    bpy.context.scene.display.light_direction = Vector((-0.5, -0.1, 0.85)).normalized()
    C.shot(NAME, (0.0, -3.6, 4.5), (0.0, 0.46, 0.05), 47)
    if "--draft" in sys.argv:
        sys.exit(0)
    laid = [n for i, n in enumerate(names) if i != last]
    front = ["bed", "clamp", "clamp-low"] + holding            # all that stands in front of the slabs, and the ground in the gaps
    got = exact.layers(C.OUT, NAME, names + front, names + front, laid, [([f"kerb{n}" for n in range(4)], (CX - N * U / 2 - 0.01, CX + N * U / 2 + 0.01, CY - N * U / 2 - 0.01, CY + N * U / 2 + 0.01))])
    out = {"size_px": [S.W, S.H], "slabs": len(T), "laid": len(laid), "inTheClamp": 1, "inTheLayerToo": front, "potOn": HOLE,
           "tiles": [{"squares": squares(t), "laid": i != last, "px": got[f"tile{i}"]["centre_px"], "part_seen": got[f"tile{i}"]["part_seen"]} for i, t in enumerate(T)]}
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump(out, f, indent=1)
    seen = [t["part_seen"] for t in out["tiles"]]
    print(seen)
    assert min(seen) > 0.6, "every slab is seen"
    print("ok:blockout", NAME)
