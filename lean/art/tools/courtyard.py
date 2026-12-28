"""The courtyard world for block-outs with a board on the ground: ground, wall, plants, a well, clothes and flat tiles.

    import courtyard as Y
    Y.ground(color, hole=(x0, x1, y0, y1)); Y.wall(2.75, color, foot); Y.plants([(x, y, r, leaves), ...])
    Y.dress(color)              # another colour for the tunic and the sleeves of Tlatoāni, after C.tla
    Y.apron(color)              # an apron over the tunic
    Y.prism(name, pts, z0, z1, color)     # a flat tile with any outline
"""
import math

import bpy
from mathutils import Vector

import blockout_classics as C
import figures as F
import scene as S

SNOW = (0.95, 0.96, 0.99)


def mesh(name, v, f, color, thick=0.0):
    me = bpy.data.meshes.new(name)
    me.from_pydata(v, [], f)
    o = bpy.data.objects.new(name, me)
    bpy.context.scene.collection.objects.link(o)
    S._finish(o, name, color, smooth=False)
    if thick:
        m = o.modifiers.new("t", "SOLIDIFY")
        m.thickness, m.offset = thick, -1
    return o


def ground(color, hole=None):
    if not hole:
        return S.box("ground", (0, 1.5, -0.15), (14, 11, 0.3), color, bevel=0)
    x0, x1, y0, y1 = hole
    return mesh("ground", [(-7, -4, 0), (7, -4, 0), (7, 7, 0), (-7, 7, 0), (x0, y0, 0), (x1, y0, 0), (x1, y1, 0), (x0, y1, 0)],
                [(0, 1, 5, 4), (1, 2, 6, 5), (2, 3, 7, 6), (3, 0, 4, 7)], color, 0.3)


def prism(name, pts, z0, z1, color, bevel=0.006):
    """A flat tile; pts go round its outline against the clock, seen from above."""
    n = len(pts)
    v = [(x, y, z0) for x, y in pts] + [(x, y, z1) for x, y in pts]
    o = mesh(name, v, [tuple(range(n - 1, -1, -1)), tuple(range(n, 2 * n))] + [(i, (i + 1) % n, n + (i + 1) % n, n + i) for i in range(n)], color)
    if bevel:
        m = o.modifiers.new("b", "BEVEL")
        m.width, m.segments = bevel, 2
    return o


def wall(y, color, foot, h=1.1, snow=False):
    S.box("wall", (0, y, h / 2), (9, 0.18, h), color, bevel=0.02)
    S.box("wall-foot", (0, y - 0.02, 0.09), (9, 0.2, 0.18), foot, bevel=0.01)
    if snow:
        S.box("wall-snow", (0, y, h + 0.03), (9, 0.24, 0.08), SNOW, bevel=0.03)


def plants(spots, snow=False):
    for i, (x, y, r, n) in enumerate(spots):
        S.pot(f"pot{i}", x, y, 0, r, r * 1.35)
        z = r * 1.3
        for j in range(n):
            a = 2 * math.pi * j / n
            u, v, w = math.cos(a), math.sin(a), 0.8 + 0.2 * (j % 3)
            C.tube(f"lf{i}{j}", [(x, y, z), (x + 0.75 * r * u, y + 0.75 * r * v, z + 1.1 * r * w), (x + 1.75 * r * u, y + 1.75 * r * v, z + r * w)],
                   0.2 * r, C.GREEN if j % 2 else C.GREEN_D, [0.6, 1, 0.2])
            if snow and j % 2:
                S.sphere(f"lfs{i}{j}", (x + 1.1 * r * u, y + 1.1 * r * v, z + 1.27 * r * w), (0.32 * r, 0.32 * r, 0.13 * r), SNOW)
        if snow:
            S.sphere(f"pots{i}", (x, y, z + 0.05 * r), (0.85 * r, 0.85 * r, 0.25 * r), SNOW)


def well(x, y, r, stone, wood, snow=False):
    S.cyl("well", (x, y, 0.2), r, 0.4, stone)
    C.torus("well-rim", (x, y, 0.4), r * 0.93, 0.05, SNOW if snow else stone)
    S.cyl("well-in", (x, y, 0.402), r * 0.8, 0.01, (0.15, 0.17, 0.24))
    for s in (-1, 1):
        S.box(f"well-post{s}", (x + s * r * 1.02, y, 0.5), (0.07, 0.07, 1.0), wood, bevel=0.01)
    S.box("well-beam", (x, y, 1.0), (2.5 * r, 0.08, 0.08), wood, bevel=0.01)
    if snow:
        S.box("well-snow", (x, y, 1.06), (2.45 * r, 0.1, 0.05), SNOW, bevel=0.02)


def dress(color):
    """Recolours the cream parts of Tlatoāni: the tunic and the sleeves."""
    m = F.mat(color)
    for o in bpy.data.objects:
        if o.name.startswith("tla-") and o.type == "MESH" and o.data.materials and all(abs(a - b) < 1e-3 for a, b in zip(o.data.materials[0].diffuse_color[:3], F.CREAM)):
            o.data.materials[0] = m


def apron(color, pocket, hem=None):
    rows, v, f = 10, [], []
    for j in range(rows + 1):
        z = 0.262 + 0.4 * j / rows
        w = 68 if z < 0.5 else 68 - 30 * (z - 0.5) / 0.16
        r = 0.25 - 0.12 * (z - 0.22) / 0.5 + 0.016
        for i in range(17):
            a = math.radians(-90 + w * (i - 8) / 8)
            v.append((r * math.cos(a), -0.01 + 0.85 * r * math.sin(a), z))
    for j in range(rows):
        for i in range(16):
            p = 17 * j + i
            f.append((p, p + 1, p + 18, p + 17))
    body = bpy.data.objects["tla-body"]
    o = mesh("apron", v, f, color)
    m = o.modifiers.new("t", "SOLIDIFY")
    m.thickness = 0.014
    o.parent = body
    if hem:
        h = mesh("apron-hem", [(x * 1.02, y * 1.02, z) for x, y, z in v[:34]], f[:16], hem)
        m = h.modifiers.new("t", "SOLIDIFY")
        m.thickness = 0.022
        h.parent = body
    t = F.rbox("apron-pocket", body, (0, -0.215, 0.38), (0.075, 0.012, 0.045), 0.01, pocket)
    t.rotation_euler = (math.radians(-12), 0, 0)
    for s in (-1, 1):
        F.rod(f"apron-strap{s}", body, (s * 0.075, -0.135, 0.65), (s * 0.095, -0.03, 0.73), 0.013, 0.013, color)


def world(name):
    bpy.context.view_layer.update()
    return bpy.data.objects[name].matrix_world.translation.copy()


def arm(side, prefix="tla"):
    """The names of all parts of one arm with its hand (side -1: his right, 1: his left)."""
    top = bpy.data.objects[f"{prefix}-arm_{'l' if side > 0 else 'r'}"]
    return [o.name for o in top.children_recursive if o.type == "MESH"]


def tail_out(side, long=1.6, lift=(12, 4, 22), turn=100):
    """Lays the one tail out to a side of the figure, past the hand, with the tip up (side -1: his right, on the left of a picture from the front).

    A painter who sees only the end of a tail beside a hand draws a second one on the other side. So the whole outer half must be seen.
    """
    for i, up in enumerate(lift):
        bpy.data.objects[f"tla-tail{i}"].rotation_euler = (math.radians(up), 0, math.radians(-side * turn) if i == 0 else 0)
    bpy.data.objects["tla-tail0"].scale = (long,) * 3
    for i, d in enumerate(((0.0, 0.18, -0.08), (0.06, 0.16, -0.02), (0.08, 0.14, 0.06))):      # each fin lies along its own part, so that the end is one tip
        fin = bpy.data.objects[f"tla-f{i}"]
        fin.location = Vector(d) * 0.46 + Vector((0, 0, 0.030 - 0.008 * i))
        fin.rotation_euler = (math.atan2(d[2], math.hypot(d[0], d[1])), 0, -math.atan2(d[0], d[1]))
        fin.scale.y *= 0.72
        fin.scale.z *= 0.72


def look_down(deg):
    bpy.data.objects["tla-head"].rotation_euler.x += math.radians(deg)


def reach(side, target, prefix="tla"):
    """Turns an arm (side -1: his right, 1: his left) so that the hand comes as near to `target` as it can. Returns the distance that is left."""
    arm = bpy.data.objects[f"{prefix}-arm_{'l' if side > 0 else 'r'}"]
    hand = f"tla-hand{side}" if prefix == "tla" else f"{prefix}-hand_{'l' if side > 0 else 'r'}"
    target = Vector(target)

    def left(a, b):
        arm.rotation_euler = (math.radians(-a), math.radians(-side * b), 0)
        return (world(hand) - target).length
    best, step = min((left(a, b), a, b) for a in range(0, 181, 20) for b in range(-60, 81, 20)), 10
    while step > 0.5:
        best = min((left(a, b), a, b) for a in (best[1] - step, best[1], best[1] + step) for b in (best[2] - step, best[2], best[2] + step))
        step *= 0.6
    left(best[1], best[2])
    return round(best[0], 3)


def lathe(name, loc, profile, color, n=32):
    """A turned thing as one object: profile is [(radius, height), ...] from below to above; it starts and ends with radius 0."""
    x, y, z = loc
    v, f = [], []
    for r, h in profile:
        v += [(x + r * math.cos(2 * math.pi * i / n), y + r * math.sin(2 * math.pi * i / n), z + h) for i in range(n)]
    for k in range(len(profile) - 1):
        f += [(k * n + i, k * n + (i + 1) % n, (k + 1) * n + (i + 1) % n, (k + 1) * n + i) for i in range(n)]
    f += [tuple(range(n - 1, -1, -1)), tuple(range(len(v) - n, len(v)))]
    me = bpy.data.meshes.new(name)
    me.from_pydata(v, [], f)
    me.validate()
    o = bpy.data.objects.new(name, me)
    bpy.context.scene.collection.objects.link(o)
    return S._finish(o, name, color)


def front(name, pts, y0, y1, color):
    """A flat thing that stands upright and faces the viewer: pts are (x, z), against the clock; it goes from y0 (near) to y1 (far)."""
    n = len(pts)
    v = [(x, y0, z) for x, z in pts] + [(x, y1, z) for x, z in pts]
    return mesh(name, v, [tuple(range(n)), tuple(range(2 * n - 1, n - 1, -1))] + [(i, n + i, n + (i + 1) % n, (i + 1) % n) for i in range(n)], color)


def waistcoat(color, pocket):
    """A waistcoat over the tunic, open a little in front, with a small watch pocket and two buttons."""
    n, v, f = 36, [], []
    zs = (0.36, 0.46, 0.56, 0.66, 0.715)
    for z in zs:
        r = 0.25 - 0.12 * (z - 0.22) / 0.5 + 0.018
        for i in range(n + 1):
            a = math.radians(-90 + 8 + 344 * i / n)
            v.append((r * math.cos(a), -0.01 + 0.86 * r * math.sin(a), z))
    for k in range(len(zs) - 1):
        f += [(k * (n + 1) + i, k * (n + 1) + i + 1, (k + 1) * (n + 1) + i + 1, (k + 1) * (n + 1) + i) for i in range(n)]
    body = bpy.data.objects["tla-body"]
    o = mesh("waistcoat", v, f, color)
    m = o.modifiers.new("t", "SOLIDIFY")
    m.thickness = 0.014
    o.parent = body
    F.rbox("watch-pocket", body, (0.10, -0.188, 0.45), (0.036, 0.012, 0.024), 0.008, pocket).rotation_euler = (math.radians(-12), 0, math.radians(26))
    for i in range(2):
        F.blob(f"vest-button{i}", body, (0.052, -0.213 + 0.03 * i, 0.42 + 0.11 * i), (0.014, 0.01, 0.014), (0.90, 0.72, 0.36))


def bowl(name, loc, r, color):
    """A shallow bowl, open above, as one object."""
    return lathe(name, loc, [(0.0, 0.0), (0.45 * r, 0.0), (0.85 * r, 0.22 * r), (r, 0.5 * r), (0.93 * r, 0.5 * r), (0.8 * r, 0.27 * r), (0.4 * r, 0.12 * r), (0.0, 0.12 * r)], color, 40)
