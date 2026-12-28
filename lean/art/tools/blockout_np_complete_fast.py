"""Block-out for the hero of `np-complete-fast`: seven chutes of a sorting wall end above one round table; one chute leads on; the chair is empty.

    blender-python lean/art/tools/blockout_np_complete_fast.py OUT_DIR

A chute is a rule that turns one question of NP into a question of B, the round table is B, and the empty chair is the fast answer that
nobody has. Asserted: every chute falls all the way from the wall to the round table, none ends anywhere else, no two meet; exactly one
chute leads away from the round table, and it falls to the second table; nothing is on the chair.
"""
import json
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bpy  # noqa: E402
from mathutils import Vector  # noqa: E402
import blockout_classics as C  # noqa: E402
import exact  # noqa: E402
import scene as S  # noqa: E402

NAME = "np-complete-fast"
B, BR, BZ = Vector((0.1, 0.35, 0)), 0.5, 0.56                # the round table: middle, radius, height
T2, T2R, T2Z = Vector((1.14, -0.24, 0)), 0.27, 0.32          # the second table
WALL_Y, HALF, SIDE, BALL, LEAVE = 1.25, 0.062, 0.05, 0.042, -40       # wall; a chute: half width, height of its sides; radius of a ball; where the new chute leaves (degrees)
STARTS = [(-1.36, 1.5), (-1.08, 1.84), (-0.72, 2.1), (-0.12, 2.22), (0.98, 2.1), (1.3, 1.75), (1.66, 1.38)]      # openings in the wall
OAKS = [(0.72, 0.5, 0.29), (0.8, 0.6, 0.38), (0.64, 0.43, 0.25), (0.84, 0.66, 0.43), (0.7, 0.47, 0.27), (0.78, 0.57, 0.34), (0.66, 0.45, 0.28)]
NEW, TABLE, TABLE_D, BALLC, CHAIR, DARK, HOOK = (0.88, 0.72, 0.5), (0.62, 0.42, 0.26), (0.42, 0.27, 0.17), (0.95, 0.83, 0.62), (0.32, 0.5, 0.56), (0.16, 0.12, 0.1), (0.4, 0.42, 0.46)
WALL, WALL_D, FLOOR, FLOOR_D, FROST, FROST_D, BEAM, SHAWL, SHAWL_D, STOVE, GLOW = (0.68, 0.76, 0.8), (0.62, 0.71, 0.76), (0.55, 0.47, 0.41), (0.5, 0.42, 0.37), (0.93, 0.97, 0.99), (0.75, 0.87, 0.94), (0.42, 0.3, 0.21), (0.74, 0.36, 0.23), (0.6, 0.27, 0.17), (0.2, 0.2, 0.23), (1.0, 0.62, 0.22)


def around(deg, r, z=0.0):
    a = math.radians(deg)
    return Vector((B.x + r * math.cos(a), B.y + r * math.sin(a), z))


def chute(name, pts, color):
    """An open wooden channel along pts; its floor is the line itself."""
    vs, n = [], len(pts)
    prof = [(-HALF - 0.012, SIDE), (-HALF, SIDE), (-HALF, 0), (HALF, 0), (HALF, SIDE), (HALF + 0.012, SIDE), (HALF + 0.012, -0.014), (-HALF - 0.012, -0.014)]
    for i, p in enumerate(pts):
        u = pts[min(i + 1, n - 1)] - pts[max(i - 1, 0)]
        s = Vector((-u.y, u.x, 0)).normalized()
        up = u.cross(s).normalized()
        up = up if up.z > 0 else -up
        vs += [p + s * a + up * b for a, b in prof]
    k = len(prof)
    fs = [(i * k + j, i * k + (j + 1) % k, (i + 1) * k + (j + 1) % k, (i + 1) * k + j) for i in range(n - 1) for j in range(k)]
    fs += [tuple(range(k)), tuple((n - 1) * k + j for j in range(k))]
    me = bpy.data.meshes.new(name)
    me.from_pydata(vs, [], fs)
    me.materials.append(S.mat(color))
    o = bpy.data.objects.new(name, me)
    bpy.context.scene.collection.objects.link(o)
    return o


def bezier(p, n=50):
    c = lambda t: (1 - t) ** 3 * p[0] + 3 * t * (1 - t) ** 2 * p[1] + 3 * t * t * (1 - t) * p[2] + t ** 3 * p[3]
    return [c(i / n) for i in range(n + 1)]


def line(a, b, n=12):
    return [a.lerp(b, i / n) for i in range(n + 1)]


def ways():
    """For each chute its pieces, from the wall to the round table. Seven different forms."""
    out = []
    for k, (x, z) in enumerate(STARTS):
        deg = 187 - 194 * k / 6
        end, far = around(deg, BR - 0.09, BZ + 0.16), around(deg, BR + 0.22, BZ + 0.3)
        p0 = Vector((x, WALL_Y - 0.03, z))
        if k == 3:                                           # a cascade: from one short chute on to the next
            y = WALL_Y - 0.1
            q = lambda a, b: Vector((a, y, b))
            pieces = [line(q(-0.12, 2.22), q(0.26, 2.04)), line(q(0.34, 1.97), q(-0.06, 1.78)), line(q(-0.14, 1.71), q(0.26, 1.52)), line(q(0.34, 1.45), q(-0.02, 1.28)),
                      bezier([q(-0.1, 1.2), q(0.12, 1.12), Vector((0.12, 0.98, 0.95)), end])]
        elif k in (0, 6):                                    # straight, then one soft bend
            pieces = [bezier([p0, p0.lerp(far, 0.45), far, end])]
        elif k == 1:                                         # a corner
            m = Vector((-0.6, 0.98, 1.18))
            pieces = [line(p0, m), line(m + Vector((0.03, -0.02, -0.05)), end)]
        elif k == 2:                                         # waves
            pts = bezier([p0, Vector((-0.72, 1.06, 1.62)), Vector((-0.26, 1.04, 1.1)), end])
            pieces = [[p + Vector((0.055 * math.sin(4 * math.pi * i / 50) * math.sin(math.pi * i / 50), 0, 0)) for i, p in enumerate(pts)]]
        elif k == 4:                                         # three steps
            a, b = Vector((0.82, WALL_Y - 0.12, 1.74)), Vector((0.56, 1.03, 1.26))
            drop = Vector((-0.02, -0.01, -0.07))
            pieces = [line(p0, a), line(a + drop, b), line(b + drop, end)]
        else:                                                # a hanging curve
            pieces = [bezier([p0, Vector((1.12, 1.05, 1.16)), Vector((0.86, 0.84, 0.86)), end])]
        out.append(pieces)
    return out


def onward():
    a = around(LEAVE, BR - 0.05, BZ + 0.012)
    d = (T2 - B).normalized()
    b = Vector((T2.x, T2.y, 0)) - Vector((d.x, d.y, 0)) * 0.13 + Vector((0, 0, T2Z + 0.1))
    return line(a, b, 20)


def table(name, at, r, z, gap=None):
    S.cyl(f"{name}-top", at + Vector((0, 0, z - 0.02)), r, 0.04, TABLE, verts=96)
    S.cyl(f"{name}-pole", at + Vector((0, 0, z / 2)), 0.05, z - 0.03, TABLE_D)
    S.cyl(f"{name}-foot", at + Vector((0, 0, 0.02)), 0.55 * r, 0.04, TABLE_D, verts=64)
    a0, a1 = (0, 360) if gap is None else (gap + 11, gap + 349)      # the rim is open where the new chute leaves
    pts = [at + Vector(((r - 0.012) * math.cos(math.radians(a)), (r - 0.012) * math.sin(math.radians(a)), z + 0.006)) for a in (a0 + (a1 - a0) * i / 90 for i in range(91))]
    C.tube(f"{name}-rim", pts, 0.014, TABLE_D)
    return [f"{name}-{k}" for k in ("top", "pole", "foot", "rim")]


def chair(x, y, deg):
    """An empty chair that looks along deg (0 = away from the viewer)."""
    a = math.radians(deg)
    f, s = Vector((-math.sin(a), math.cos(a), 0)), Vector((math.cos(a), math.sin(a), 0))
    at = lambda u, v, z: Vector((x, y, 0)) + s * u + f * v + Vector((0, 0, z))
    h, w = 0.33, 0.155
    S.box("chair-seat", at(0, 0, h), (2 * w + 0.04, 2 * w + 0.04, 0.035), CHAIR, rot=(0, 0, deg), bevel=0.01)
    for u in (-w, w):
        S.capsule(f"chair-front{u}", at(u, w, 0.01), at(u, w, h), 0.015, CHAIR)
        S.capsule(f"chair-back{u}", at(u, -w, 0.01), at(u, -w - 0.03, h + 0.36), 0.015, CHAIR)
    for k, z in enumerate((0.16, 0.33)):
        S.capsule(f"chair-rail{k}", at(-w, -w - 0.02, h + z), at(w, -w - 0.02, h + z), 0.017, CHAIR)
    return [o.name for o in bpy.data.objects if o.name.startswith("chair")], at(0, 0, h)


def ball(name, p, lift=0.0):
    S.sphere(name, p + Vector((0, 0, BALL + lift)), (BALL,) * 3, BALLC)
    return name


def check(all_ways, new):
    for k, pieces in enumerate(all_ways):
        pts = [p for piece in pieces for p in piece]
        assert all(q.z < p.z - 1e-5 for p, q in zip(pts, pts[1:])), f"chute {k} falls all the way"
        assert (pts[-1] - B).to_2d().length < BR - 0.05 and pts[-1].z > BZ + 0.1, f"chute {k} ends above the round table"
        assert pts[0].y > WALL_Y - 0.15 and all((p - T2).to_2d().length > T2R + 0.1 for p in pts), "it starts at the wall and does not touch the second table"
    near = min((p - q).length for i, a in enumerate(all_ways) for b in all_ways[i + 1:] for pa in a for p in pa[::3] for pb in b for q in pb[::3])
    print("nearest two chutes", round(near, 3))
    assert near > 2 * HALF + 0.03, "no two chutes meet"
    assert all(q.z < p.z for p, q in zip(new, new[1:])) and (new[0] - B).to_2d().length < BR and (new[-1] - T2).to_2d().length < T2R and new[-1].z > T2Z, "the new chute falls from the round table to the second one"
    return near


def room():
    for k in range(-9, 10):
        S.box(f"board{k}", (0.42 * k, 0.6, -0.012), (0.41, 5, 0.024), FLOOR if k % 2 else FLOOR_D, bevel=0.004)
    S.box("under", (0, 0.6, -0.05), (10, 6, 0.04), FLOOR_D, bevel=0)
    for k in range(-11, 12):
        S.box(f"plank{k}", (0.36 * k, WALL_Y + 0.05, 1.6), (0.352, 0.06, 3.3), WALL if k % 2 else WALL_D, bevel=0.004)
    # a window with frost flowers at the left, a small stove below it
    wx, wz = -2.05, 1.72
    S.box("window", (wx, WALL_Y, wz), (0.72, 0.05, 0.86), FROST, bevel=0)
    for dx in (-0.37, 0, 0.37):
        S.box(f"bar-v{dx}", (wx + dx, WALL_Y - 0.04, wz), (0.05, 0.06, 0.92), BEAM, bevel=0.006)
    for dz in (-0.44, 0, 0.44):
        S.box(f"bar-h{dz}", (wx, WALL_Y - 0.04, wz + dz), (0.8, 0.06, 0.05), BEAM, bevel=0.006)
    for sx in (-1, 1):
        for z0 in (-0.41, 0.03):
            for j in range(4):
                a = math.radians(20 + 24 * j)
                o = Vector((wx + sx * 0.34, WALL_Y - 0.035, wz + z0))
                C.tube(f"frost{sx}{z0}{j}", [o, o + Vector((-sx * 0.12 * math.cos(a), 0, 0.12 * math.sin(a))), o + Vector((-sx * 0.22 * math.cos(a + 0.15), 0, 0.22 * math.sin(a + 0.15)))], 0.014, FROST_D, [1, 0.8, 0.2])
    S.box("stove", (-2.02, 0.75, 0.4), (0.46, 0.42, 0.62), STOVE, bevel=0.03)
    S.box("stove-door", (-2.02, 0.535, 0.4), (0.26, 0.02, 0.24), GLOW, bevel=0.01)
    for sx in (-1, 1):
        S.box(f"stove-leg{sx}", (-2.02 + 0.17 * sx, 0.6, 0.05), (0.05, 0.05, 0.1), STOVE, bevel=0.005)
    S.cyl("stove-pipe", (-2.02, 0.95, 0.98), 0.055, 0.6, STOVE)
    # a shelf with parcels at the right
    S.box("shelf", (2.2, WALL_Y - 0.12, 1.28), (0.7, 0.26, 0.04), BEAM, bevel=0.006)
    for j, (x, w, h) in enumerate(((2.02, 0.2, 0.16), (2.26, 0.22, 0.24))):
        S.box(f"parcel{j}", (x, WALL_Y - 0.12, 1.3 + h / 2), (w, 0.2, h), (0.72, 0.56, 0.38), bevel=0.01)
        S.box(f"parcel-band{j}", (x, WALL_Y - 0.12, 1.3 + h / 2), (0.02, 0.206, h + 0.006), SHAWL, bevel=0)


def mouth(k, p):
    """The opening in the wall from which a chute comes."""
    S.box(f"mouth{k}", (p.x, WALL_Y + 0.012, p.z + 0.07), (0.25, 0.03, 0.23), BEAM, bevel=0.008)
    S.box(f"mouth-in{k}", (p.x, WALL_Y - 0.004, p.z + 0.07), (0.19, 0.02, 0.17), DARK, bevel=0)
    return [f"mouth{k}", f"mouth-in{k}"]


def lever(prefix_hand, hook_at):
    """A long lever from the hand to the side of the new chute, with a hook that goes round its edge."""
    m = world(prefix_hand)
    top = hook_at + Vector((0.03, 0.0, 0.07))
    S.capsule("lever", m + (m - top).normalized() * 0.03, top, 0.012, TABLE_D)
    C.tube("lever-hook", [top, top + Vector((-0.03, -0.005, 0.012)), hook_at + Vector((-0.02, 0, 0.035)), hook_at + Vector((-0.012, 0.006, -0.012))], 0.0085, HOOK)
    return ["lever", "lever-hook"]


def world(name):
    bpy.context.view_layer.update()
    return bpy.data.objects[name].matrix_world.translation.copy()


def tables(all_ways, new, colors):
    over = []
    for k, pieces in all_ways:
        for j, piece in enumerate(pieces):
            over.append(chute(f"chute{k}-{j}", piece, colors[k]).name)
        over += mouth(k, pieces[0][0])
    over.append(chute("onward", new, NEW).name)
    over += table("round", B, BR, BZ, gap=LEAVE) + table("second", T2, T2R, T2Z)
    return over


def new_side(new, i):
    """A point on the back edge of the new chute."""
    u = (new[-1] - new[0]).normalized()
    s = Vector((-u.y, u.x, 0)).normalized()
    return new[i] + s * (HALF + 0.006) + Vector((0, 0, SIDE))


def shawl():
    body = bpy.data.objects["tla-body"]
    bpy.ops.mesh.primitive_cone_add(vertices=48, radius1=0.25, radius2=0.14, depth=0.2)
    o = S._finish(bpy.context.active_object, "tla-shawl", SHAWL)
    o.parent, o.location, o.scale = body, (0, 0.0, 0.63), (1, 0.88, 1)
    o = C.torus("tla-shawl-edge", (0, 0.0, 0.735), 0.15, 0.04, SHAWL_D, rot=(4, 0, 0))
    o.parent = body


def quiet(over, more=()):
    for o in bpy.data.objects:
        if o.name in over or o.name.startswith(("plank", "bar", "window", "frost", "shelf", "parcel") + tuple(more)):
            o.display.show_shadows = False


def build():
    C.start(False)
    room()
    w, new = ways(), onward()
    near = check(w, new)
    over = tables(list(enumerate(w)), new, OAKS)
    balls = [ball(f"ball{j}", around(d, r, BZ)) for j, (d, r) in enumerate(((210, 0.24), (100, 0.1), (330, 0.16)))]
    for j, (k, piece, i) in enumerate(((0, 0, 22), (2, 0, 12), (4, 1, 6), (5, 0, 24), (3, 4, 24))):      # balls on their way down
        balls.append(ball(f"ball-way{j}", w[k][piece][i]))
    seats, seat = chair(-0.2, -0.42, -28)
    C.tla((-1.33, -0.1, 0), 1.18, facing=30, aim_r=(20, 12, 0), aim_l=(74, 0, 0), tail=-40)
    shawl()
    h = world("tla-hand1")
    balls.append(ball("ball-hand", h, 0.004))
    S.box("crate", (1.68, -0.3, 0.16), (0.42, 0.4, 0.32), BEAM, bevel=0.012)
    C.mac((1.68, -0.3, 0.32), 0.56, facing=-60, aim_r=(84, -6, 0), aim_l=(20, 18, 0), mood="happy")
    over += lever("mac-hand_r", new_side(new, 11))
    assert all((world(b) - seat).length > 0.3 for b in balls), "nothing is on the chair"
    quiet(over + balls + seats)
    return over + balls + seats, balls, w, near


if __name__ == "__main__":
    os.makedirs(C.OUT, exist_ok=True)
    over, balls, w, near = build()
    hands = [C.holding("tla", 1), C.holding("mac", -1)]      # a hand that holds a thing of the layer is in the layer, and in the bare layout
    C.SKY = WALL
    bpy.context.scene.display.light_direction = Vector((-0.25, 0.25, 0.93)).normalized()
    C.shot(NAME, (0.28, -3.85, 2.0), (0.06, 0.35, 0.97), 31.5)
    chutes = [n for n in over if n.startswith("chute")]
    seen = {k: v["part_seen"] for k, v in exact.layers(C.OUT, NAME, chutes + ["onward", "chair-seat"] + balls, over + hands, bare=over).items()}
    print(seen)
    assert min(seen[c] for c in chutes) > 0.6 and seen["onward"] > 0.6 and min(seen[b] for b in balls) > 0.4
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump({"chutesOnTheWall": len(w), "endAboveTheRoundTable": len(w), "chutesFromTheRoundTable": 1, "chairs": 1, "onTheChair": 0, "balls": len(balls), "nearestTwoChutesM": round(near, 3), "partSeen": seen, "size_px": [S.W, S.H]}, f, indent=1)
    print("ok:blockout", NAME)
