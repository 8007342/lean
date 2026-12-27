"""Block-out for the hero of `mathlib-sperner`: the triangle of 16 tiles with 15 coloured studs, and the way of the thread.

    blender-python lean/art/tools/blockout_sperner.py OUT_DIR
        # OUT_DIR/mathlib-sperner.png (1600x1000), -bare.png, -mask.png, -overlay.png (exact.py) and counts.json

All colours, tiles and the way come from lean/art/mathlib-sperner/layout.json. The script checks the rule for the colours, counts the tiles with
all three colours, and follows the thread over the floor: it lists the tiles that the thread enters and the edges that it crosses.
Red corner: front left. Teal corner: far. Yellow corner: front right. So Mācron, who stands near the red-teal side, hides no stud.
"""
import json
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import bpy  # noqa: E402
from bpy_extras.object_utils import world_to_camera_view  # noqa: E402
from mathutils import Vector  # noqa: E402
from mathutils.geometry import interpolate_bezier  # noqa: E402
import blockout_classics as C  # noqa: E402
import exact  # noqa: E402
import figures as F  # noqa: E402
import scene as S  # noqa: E402

NAME = "mathlib-sperner"
with open(os.path.join(HERE, "..", NAME, "layout.json")) as f:
    L = json.load(f)
STUDS, TILES = L["studs"], [tuple(t) for t in L["tiles"]]
SIDE, OX, OY = 2.55, -1.52, -0.7                            # the big triangle
CORNER = {"red": (0.0, 0.0), "teal": (0.5, math.sqrt(3) / 2), "yellow": (1.0, 0.0)}
COL = {"red": (0.88, 0.13, 0.13), "teal": (0.05, 0.7, 0.66), "yellow": (1.0, 0.8, 0.1)}
TILE, TILE2, JOINT = (0.46, 0.41, 0.46), (0.62, 0.57, 0.6), (0.25, 0.2, 0.23)
SANDY, WALL, WALL_D, WHITE = (0.87, 0.75, 0.55), (0.93, 0.84, 0.68), (0.8, 0.52, 0.36), (1.0, 1.0, 0.98)
T = 0.03                                                    # the top of the tiles
STUD_R, THREAD = 0.052, 0.0125


def at(p, z=T):
    i, j, k = [int(c) / 4 for c in p]
    x, y = [i * CORNER["red"][n] + j * CORNER["teal"][n] + k * CORNER["yellow"][n] for n in (0, 1)]
    return Vector((OX + SIDE * x, OY + SIDE * y, z))


def mid(ps):
    return sum((at(p) for p in ps), Vector()) / len(ps)


def check_numbers():
    pts = {f"{i}{j}{4 - i - j}" for i in range(5) for j in range(5 - i)}
    assert set(STUDS) == pts and len(pts) == 15
    assert STUDS["400"] == "red" and STUDS["040"] == "teal" and STUDS["004"] == "yellow"
    for p, c in STUDS.items():                              # Sperner's rule: a point has the colour of a corner that it leans on
        assert p["red teal yellow".split().index(c)] != "0", (p, c)
    small = {frozenset(t) for t in TILES}
    edge = lambda a, b: sorted(abs(int(x) - int(y)) for x, y in zip(a, b)) == [0, 1, 1]
    assert len(small) == len(TILES) == 16 and all(edge(a, b) and edge(b, c) and edge(a, c) for a, b, c in TILES)
    full = [t for t in TILES if len({STUDS[p] for p in t}) == 3]
    assert {frozenset(t) for t in full} == {frozenset(t) for t in L["tilesWithThreeColours"]} and len(full) % 2 == 1
    walk = [frozenset(t) for t in L["threadWalk"]]
    assert walk[-1] == frozenset(L["macronStandsIn"]) and walk[-1] in {frozenset(t) for t in full}
    doors = [tuple(L["threadEntersThroughSide"])] + [tuple(sorted(a & b)) for a, b in zip(walk, walk[1:])]
    assert all({STUDS[p] for p in d} == {"red", "teal"} for d in doors), "only through doors with a red and a teal end"
    return full, doors


def edges():
    out = set()
    for t in TILES:
        for a in range(3):
            out.add(tuple(sorted((t[a], t[(a + 1) % 3]))))
    assert len(out) == 30
    return sorted(out)


def floor():
    base = [at(p, 0.012) for p in ("400", "004", "040")]
    c = sum(base, Vector()) / 3
    C.poly("bed", [c + (p - c) * 1.075 for p in base], JOINT, 0.024)
    for i, t in enumerate(TILES):
        q = [at(p) for p in t]
        up = sum(p.y < min(r.y for r in q) + 1e-6 for p in q) == 2          # two quiet greys, for tiles that point away and to us
        o = C.poly(f"tile{i}", q, TILE if up else TILE2)
        if o.data.polygons[0].normal.z < 0:
            o.data.flip_normals()
    for i, (a, b) in enumerate(edges()):                    # the joints, drawn as thin dark strips
        p, q = at(a, T + 0.001), at(b, T + 0.001)
        d = (q - p).normalized() * 0.008
        n = Vector((-d.y, d.x, 0))
        o = C.poly(f"joint{i}", [p - n, q - n, q + n, p + n], JOINT)
        if o.data.polygons[0].normal.z < 0:
            o.data.flip_normals()
    for p, c in STUDS.items():
        o = S.sphere(f"stud{p}", at(p, T), (STUD_R, STUD_R, 0.034), COL[c])
        o.name = f"stud{p}"


def way(doors, hand):
    """The thread: from outside, through the middle of each door, to the tile of Mācron, and up to his spool."""
    walk = L["threadWalk"]
    first = mid(doors[0])
    pts = [first + Vector((-0.42, -0.1, 0)), first + Vector((-0.2, 0.05, 0))]
    for d, e, t in zip(doors, doors[1:], walk):
        pts += [mid(d), (mid(d) + mid(e)) / 4 + mid(t) / 2]
    pts.append(mid(doors[-1]))
    pts.append(mid(doors[-1]) * 0.6 + mid(walk[-1]) * 0.4)
    z = T + THREAD
    pts = [Vector((p.x, p.y, z if i > 1 else THREAD)) for i, p in enumerate(pts)]
    o = C.tube("thread", pts + [Vector(((pts[-1].x + hand.x) / 2, (pts[-1].y + hand.y) / 2, z + 0.09)), hand], THREAD, WHITE)
    for b in o.data.splines[0].bezier_points:
        b.handle_left_type = b.handle_right_type = "AUTO"
    o.data.splines[0].resolution_u = 24
    bp, line = o.data.splines[0].bezier_points, []
    for a, b in zip(bp, bp[1:]):
        line += interpolate_bezier(a.co, a.handle_right, b.handle_left, b.co, 60)
    seen, names = [], []                                    # follow the middle line of the tube over the floor
    for q in line:
        if q.z > T + 0.05:
            continue
        for t in TILES:
            if inside(q, t) and (not seen or seen[-1] != set(t)):
                seen.append(set(t))
                names.append(list(t))
    assert seen == [set(t) for t in walk], names
    assert min((Vector((q.x, q.y)) - at(p).xy).length for q in line for p in STUDS) > STUD_R + THREAD, "it touches no stud"
    return names


def inside(q, t):
    a, b, c = [at(p) for p in t]
    s = [(v - u).x * (q - u).y - (v - u).y * (q - u).x for u, v in ((a, b), (b, c), (c, a))]
    return all(x > 0 for x in s) or all(x < 0 for x in s)


# ---------------------------------------------------------------- the courtyard: no square tiles, no hedges
def yard():
    S.box("ground", (0, 1.0, -0.02), (12, 9, 0.04), SANDY, bevel=0)
    wy = 2.35
    S.box("wall", (0, wy, 0.55), (9, 0.18, 1.1), WALL, bevel=0.02)
    S.box("wall-foot", (0, wy - 0.02, 0.09), (9, 0.2, 0.18), WALL_D, bevel=0.01)
    S.box("wall-cap", (0, wy, 1.12), (9, 0.26, 0.07), WALL_D, bevel=0.02)
    S.box("seat", (-1.55, wy - 0.3, 0.26), (1.3, 0.36, 0.08), S.WOOD)
    for x in (-2.05, -1.05):
        S.box(f"seat-leg{x}", (x, wy - 0.3, 0.11), (0.1, 0.3, 0.22), S.WOOD_D)
    S.cyl("jug", (-1.8, wy - 0.3, 0.42), 0.09, 0.24, (0.78, 0.42, 0.26))
    S.sphere("jug-top", (-1.8, wy - 0.3, 0.54), (0.09, 0.09, 0.05), (0.86, 0.52, 0.34))
    for i, (x, y, r, n) in enumerate(((-2.35, 1.1, 0.17, 11), (-0.72, 2.0, 0.15, 9), (0.55, 2.02, 0.14, 9), (2.35, 1.95, 0.18, 11), (-2.25, -0.35, 0.14, 9))):
        S.pot(f"pot{i}", x, y, 0, r, r * 1.35)
        z = r * 1.3
        for k in range(n):
            a = 2 * math.pi * k / n
            u, v, w = math.cos(a), math.sin(a), 0.8 + 0.2 * (k % 3)
            C.tube(f"lf{i}{k}", [(x, y, z), (x + 0.75 * r * u, y + 0.75 * r * v, z + 1.1 * r * w), (x + 1.75 * r * u, y + 1.75 * r * v, z + 1.0 * r * w)], 0.2 * r, C.GREEN if k % 2 else C.GREEN_D, [0.6, 1, 0.2])


def kneel():
    """Tlatoāni on his knees, with a tiler's knee pads."""
    for o in list(bpy.data.objects):
        if o.name.startswith(("tla-thigh", "tla-foot", "tla-toe")):
            bpy.data.objects.remove(o, do_unlink=True)
    body = bpy.data.objects["tla-body"]
    for s in (-1, 1):
        F.rod(f"tla-knee{s}", body, (s * 0.115, -0.08, 0.36), (s * 0.125, -0.16, 0.225), 0.085, 0.082, F.PINK)
        F.rod(f"tla-shin{s}", body, (s * 0.125, -0.14, 0.215), (s * 0.14, 0.22, 0.2), 0.07, 0.055, F.PINK)
        F.blob(f"pad{s}", body, (s * 0.125, -0.19, 0.225), (0.098, 0.07, 0.088), (0.36, 0.26, 0.2))
        F.blob(f"pad-in{s}", body, (s * 0.125, -0.246, 0.245), (0.055, 0.022, 0.045), (0.6, 0.45, 0.32))


def bag(x, y):
    """A low tiler's bag of leather, open, with loose studs of the three colours; its strap lies on the ground."""
    brown, dark = (0.55, 0.36, 0.22), (0.38, 0.24, 0.15)
    S.box("bag", (x, y, 0.085), (0.4, 0.25, 0.17), brown, rot=(0, 0, -14), bevel=0.05)
    S.box("bag-in", (x, y, 0.166), (0.33, 0.18, 0.012), dark, rot=(0, 0, -14), bevel=0.004)
    S.box("bag-flap", (x + 0.045, y + 0.15, 0.2), (0.38, 0.02, 0.16), brown, rot=(-24, 0, -14), bevel=0.008)
    C.tube("strap", [(x + 0.19, y - 0.03, 0.12), (x + 0.3, y - 0.12, 0.02), (x + 0.24, y - 0.27, 0.02), (x + 0.02, y - 0.27, 0.02), (x - 0.13, y - 0.2, 0.02), (x - 0.19, y + 0.03, 0.12)], 0.016, dark)
    for i, (dx, dy, c) in enumerate(((-0.105, 0.03, "red"), (-0.01, -0.035, "yellow"), (0.09, -0.05, "teal"), (0.0, 0.045, "teal"), (0.1, 0.025, "red"), (-0.1, -0.045, "yellow"))):
        S.sphere(f"bagstud{i}", (x + dx, y + dy, 0.185), (0.045, 0.045, 0.03), COL[c])


def world(name):
    bpy.context.view_layer.update()
    return bpy.data.objects[name].matrix_world.translation.copy()


def build():
    full, doors = check_numbers()
    C.start(False)
    yard()
    floor()
    spot = mid(L["macronStandsIn"])
    C.mac((spot.x + 0.03, spot.y + 0.02, T), 0.42, facing=-14, aim_r=(62, 20, 0), aim_l=(20, 16, 0), mood="curious")
    h = world("mac-hand_r")
    for nm, dz, r, d, col in (("a", -0.036, 0.034, 0.012, C.BLOCK), ("b", 0, 0.028, 0.06, WHITE), ("c", 0.036, 0.034, 0.012, C.BLOCK)):
        S.cyl(f"spool-{nm}", (h.x - 0.012, h.y - 0.025, h.z + dz), r, d, col)
    names = way(doors, Vector((h.x - 0.035, h.y - 0.035, h.z - 0.01)))
    C.tla((1.1, 1.16, -0.13), 1.12, facing=-36, aim_r=(58, 6, 0), aim_l=(38, 4, 0), tail=42, head_tilt=5)
    kneel()
    hand = world("tla-hand1")
    bag(hand.x + 0.12, hand.y - 0.12)
    assert len([o for o in bpy.data.objects if o.name.startswith("tile")]) == 16 and len([o for o in bpy.data.objects if o.name.startswith("stud")]) == 15
    return full, doors, names


if __name__ == "__main__":
    os.makedirs(C.OUT, exist_ok=True)
    full, doors, names = build()
    bpy.context.scene.display.light_direction = Vector((0.0, 0.02, 1.0)).normalized()
    C.shot(NAME, (0.0, -3.7, 4.1), (0.0, 0.46, 0.1), 46.5)
    cam = bpy.context.scene.camera

    def px(p):
        v = world_to_camera_view(bpy.context.scene, cam, p)
        return [round(v.x * S.W, 1), round((1 - v.y) * S.H, 1)]

    tiles, studs, joints = [f"tile{i}" for i in range(16)], [f"stud{p}" for p in STUDS], [f"joint{i}" for i in range(30)]
    got = exact.layers(C.OUT, NAME, tiles + studs + joints + ["thread"], joints + studs + ["thread"], studs + ["thread"])
    out = {"size_px": [S.W, S.H], "corners_px": {STUDS[p]: px(at(p)) for p in ("400", "040", "004")},
           "studs": [{"point": p, "colour": c, "px": px(at(p, T + 0.02)), **got[f"stud{p}"]} for p, c in STUDS.items()],
           "tiles": [{"points": list(t), "colours": [STUDS[p] for p in t], "allThree": t in full, "corners_px": [px(at(p)) for p in t], "part_seen": got[f"tile{i}"]["part_seen"]} for i, t in enumerate(TILES)],
           "threadCrosses": [{"edge": list(d), "px": px(mid(d))} for d in doors], "tilesOnTheThread": names, "thread": got["thread"]}
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump(out, f, indent=1)
    print(json.dumps({k: v["part_seen"] for k, v in got.items()}))
    assert all(got[p]["part_seen"] > 0.6 for p in studs), "all studs are seen"
    assert all(got[t]["part_seen"] > 0.3 for t in tiles), "all tiles are seen"
    print("ok:blockout", NAME)
