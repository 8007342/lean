"""Block-out for the hero of `ns-space-spin`: three pinwheels at three speeds, and Mācron watches the fastest.

    blender-python lean/art/tools/blockout_ns_space_spin.py OUT_DIR
        # OUT_DIR/ns-space-spin.png (1600x1000), the exact layer of the three wheels, and OUT_DIR/counts.json

The blur is computed, not drawn by hand: each wheel turns by its speed during one short exposure, and the colour of each small cell is the part
of that time in which a blade covers it. The order on the rail is gentle, nearly still, fast: no row that grows and seems to run into a
break. Asserted: exactly three wheels on the rail, speeds that differ by a factor of 4 or more, no wheel hidden, Mācron faces the fastest.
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

NAME = "ns-space-spin"
RAIL_Y, RAIL_Z, HUB_Z, R = 0.9, 0.78, 1.43, 0.27
WHEELS = [("gentle", -0.2, 34), ("still", 0.45, 3), ("fast", 1.1, 380)]        # name, place on the rail, degrees turned during the exposure
AMBER, AMBER_L, AMBER_D = (0.9, 0.45, 0.05), (0.98, 0.68, 0.2), (0.62, 0.32, 0.08)
SKY, CLOUD, CLOUD_L, RAIL, RAIL_D, SLAB, SLAB_D = (0.87, 0.86, 0.76), (0.5, 0.54, 0.6), (0.63, 0.66, 0.7), (0.66, 0.67, 0.68), (0.52, 0.54, 0.56), (0.79, 0.74, 0.64), (0.72, 0.67, 0.58)
OAK, HILL, HILL_D, SCARF, SCARF_L, ROOF = (0.58, 0.41, 0.26), (0.58, 0.64, 0.5), (0.5, 0.58, 0.47), (0.33, 0.45, 0.58), (0.92, 0.88, 0.76), (0.72, 0.45, 0.34)


def blade(r, a):
    """The colour of a wheel that stands still at radius r (part of R) and angle a (degrees), or None between the blades."""
    b = (a - 38 * r) % 90                                    # four curved blades
    w = 70 * (1 - r) ** 0.55 + 10
    if b > w:
        return None
    return AMBER_L if b > 0.55 * w else AMBER


def wheel(name, x, y, z, radius, turn, prefix="wheel"):
    """One object: small cells, each with the mean colour over the exposure; cells that a blade hardly ever covers are left out."""
    nr, na, m = 44, 360, max(2, min(90, int(turn / 2)))
    vs, groups = [], {}
    for i in range(nr + 1):
        for k in range(na):
            t = 2 * math.pi * k / na
            vs.append((radius * (0.05 + 0.95 * i / nr) * math.cos(t), 0, radius * (0.05 + 0.95 * i / nr) * math.sin(t)))
    for i in range(nr):
        for k in range(na):
            got = [blade((i + 0.5) / nr, 360 * (k + 0.5) / na - turn * j / m) for j in range(m)]
            on = [c for c in got if c]
            part = round(len(on) / m * 10) / 10
            if part < 0.15:
                continue
            c = [sum(q[n] for q in on) / len(on) for n in range(3)]
            c = tuple(round(20 * (part * v + (1 - part) * s)) / 20 for v, s in zip(c, SKY))
            groups.setdefault(c, []).append((i * na + k, i * na + (k + 1) % na, (i + 1) * na + (k + 1) % na, (i + 1) * na + k))
    me = bpy.data.meshes.new(f"{prefix}-{name}")
    me.from_pydata(vs, [], [f for fs in groups.values() for f in fs])
    for c in groups:
        me.materials.append(S.mat(c))
    me.polygons.foreach_set("material_index", [n for n, fs in enumerate(groups.values()) for _ in fs])
    o = bpy.data.objects.new(f"{prefix}-{name}", me)
    bpy.context.scene.collection.objects.link(o)
    o.location = (x, y, z)
    o.display.show_shadows = False
    return o


def terrace():
    for i in range(-7, 8):
        for j in range(-6, 3):
            S.box(f"slab{i}_{j}", (0.62 * i, 0.62 * j - 0.02, -0.02), (0.6, 0.6, 0.04), SLAB if (i + j) % 2 else SLAB_D, bevel=0.008)
    S.box("rail-top", (0, RAIL_Y, RAIL_Z - 0.03), (7, 0.16, 0.06), RAIL, bevel=0.012)
    S.box("rail-low", (0, RAIL_Y, 0.14), (7, 0.08, 0.05), RAIL_D, bevel=0.008)
    for k in range(-13, 14):
        S.box(f"rail-bar{k}", (0.24 * k + 0.12, RAIL_Y, 0.44), (0.045, 0.045, 0.6), RAIL_D, bevel=0.006)
    for x in (-1.9, -0.65, 1.68):
        S.box(f"rail-post{x}", (x, RAIL_Y, 0.4), (0.15, 0.18, 0.82), RAIL, bevel=0.012)
    for k in range(24):                                      # far hills and roofs below the terrace
        S.sphere(f"hill{k}", (-14 + 1.25 * k, 16 + (k % 3), -1.75 + 0.3 * (k % 2)), (1.6, 1.0, 1.3), HILL if k % 2 else HILL_D)
    for k, (x, y) in enumerate(((-3.4, 7), (3.2, 8), (5.2, 9), (-5.6, 9))):
        S.box(f"far-house{k}", (x, y, -1.1), (1.5, 1.2, 1.5), SLAB, bevel=0)
        C.poly(f"far-roof{k}", [(x - 0.95, y - 0.7, -0.4), (x + 0.95, y - 0.7, -0.4), (x + 0.6, y + 0.1, 0.12), (x - 0.6, y + 0.1, 0.12)], ROOF, 0.05)
    n = 0
    for x, z, r in ((-7.5, 4.0, 1.5), (-5.0, 4.5, 1.2), (6.5, 4.2, 1.6), (9.0, 4.6, 1.4), (1.2, 5.6, 1.1)):          # dark clouds far off; no lightning
        for k in range(5):
            S.sphere(f"cloud{n}", (x + 0.75 * r * (k - 2), 22 + 0.2 * k, z + 0.3 * r * (k % 2)), (r, 0.3, 0.55 * r), CLOUD if k % 2 else CLOUD_L)
            n += 1
    for j, (x, y, r, h) in enumerate(((-2.05, 0.35, 0.22, 0.32), (2.05, 0.1, 0.24, 0.36))):
        S.pot(f"pot{j}", x, y, 0, r, h)
        for k in range(12):
            a = 2 * math.pi * k / 12
            p = lambda t, q: (x + 1.5 * r * t * math.cos(a) + 0.12 * t * t, y + 1.5 * r * t * math.sin(a), h + q)
            C.tube(f"leaf{j}{k}", [p(0.1, 0), p(0.5, 0.26), p(1.0, 0.33), p(1.3, 0.22)], 0.026, C.GREEN if k % 2 else C.GREEN_D, [0.8, 1, 0.7, 0.15])


def world(name):
    bpy.context.view_layer.update()
    return bpy.data.objects[name].matrix_world.translation.copy()


def streamer(name, p, length, drop, width, color, waves):
    """A band that streams to the right in the wind."""
    vs, n = [], 60
    for i in range(n + 1):
        t = i / n
        z = p.z + 0.05 * t ** 0.6 * math.sin(2 * math.pi * waves * t) - drop * t
        for s in (-1, 1):
            vs.append((p.x + length * t, p.y + 0.03 * math.sin(5 * t), z + s * width / 2 * (1 - 0.35 * t)))
    me = bpy.data.meshes.new(name)
    me.from_pydata(vs, [], [(2 * i, 2 * i + 1, 2 * i + 3, 2 * i + 2) for i in range(n)])
    o = bpy.data.objects.new(name, me)
    bpy.context.scene.collection.objects.link(o)
    o.data.materials.append(S.mat(color))
    m = o.modifiers.new("t", "SOLIDIFY")
    m.thickness, m.offset = 0.008, 0
    return o


def build():
    C.start(False)
    terrace()
    for name, x, turn in WHEELS:
        S.capsule(f"pole-{name}", (x, RAIL_Y, RAIL_Z), (x, RAIL_Y, HUB_Z), 0.016, OAK)
        S.sphere(f"foot-{name}", (x, RAIL_Y, RAIL_Z), (0.05, 0.05, 0.03), OAK)
        wheel(name, x, RAIL_Y - 0.05, HUB_Z, R, turn)
        S.sphere(f"hub-{name}", (x, RAIL_Y - 0.06, HUB_Z), (0.026, 0.02, 0.026), AMBER_D)
    # Tlatoāni at the left holds a ribbon on a stick; the end of the scarf flies the same way
    C.tla((-1.06, 0.2, 0), 1.25, facing=26, aim_r=(20, 12, 0), aim_l=(112, 26, 0), tail=40, head_tilt=-3)
    body = bpy.data.objects["tla-body"]
    for k in range(2):
        o = C.torus(f"tla-scarf{k}", (0, -0.03, 0.735 - 0.055 * k), 0.155 + 0.012 * k, 0.042, SCARF if k else SCARF_L, rot=(8, 0, 0))
        o.parent = body
    h = world("tla-hand1")
    S.capsule("stick", h + Vector((-0.02, 0, -0.14)), h + Vector((0.05, -0.02, 0.24)), 0.011, OAK)
    streamer("ribbon", h + Vector((0.05, -0.025, 0.23)), 0.42, 0.04, 0.05, SCARF, 1.3)
    # Mācron on the post at the right end faces the fastest wheel and holds its own small pinwheel up beside it
    fast = Vector((WHEELS[2][1], RAIL_Y, 0))
    at = Vector((1.68, RAIL_Y - 0.02, 0.81))
    C.mac(at, 0.5, facing=-58, aim_r=(104, 24, 0), aim_l=(24, 18, 0), mood="curious")
    m = world("mac-hand_r")
    top = m + Vector((-0.09, -0.04, 0.12))
    S.capsule("own-stick", m + Vector((0.005, 0.0, -0.05)), top, 0.007, OAK)
    wheel("own", top.x, top.y - 0.02, top.z, 0.085, 3, prefix="small")
    S.sphere("own-hub", (top.x, top.y - 0.028, top.z), (0.01, 0.008, 0.01), AMBER_D)
    for o in bpy.data.objects:                               # far things and thin things throw no shadow on the wheels and the faces
        if o.name.startswith(("cloud", "hill", "far-", "pole", "ribbon", "stick", "own", "small", "hub", "leaf")):
            o.display.show_shadows = False
    a = math.radians(-58)
    look, to = Vector((math.sin(a), -math.cos(a), 0)), (fast - at)
    to.z = 0
    off = math.degrees(look.angle(to))
    print("Mācron looks", round(off), "degrees past the fastest wheel; own wheel to the fastest", round((top - Vector((fast.x, RAIL_Y, HUB_Z))).length, 2))
    assert off < 45, "Mācron faces the fastest wheel"
    turns = sorted(t for _, _, t in WHEELS)
    assert len(WHEELS) == 3 and all(b >= 4 * a for a, b in zip(turns, turns[1:])), "three wheels, three clearly different speeds"
    assert WHEELS[1][2] == turns[0], "not in the order of their speeds"


if __name__ == "__main__":
    os.makedirs(C.OUT, exist_ok=True)
    build()
    C.SKY = SKY
    bpy.context.scene.display.light_direction = Vector((-0.3, 0.25, 0.92)).normalized()
    C.shot(NAME, (0.05, -3.6, 1.45), (0.05, 0.4, 0.88), 37)
    three = [f"wheel-{w[0]}" for w in WHEELS]
    over = three + [f"hub-{w[0]}" for w in WHEELS]
    seen = {k: v["part_seen"] for k, v in exact.layers(C.OUT, NAME, three, over, bare=over).items()}
    print(seen)
    assert min(seen.values()) > 0.93, "no wheel is hidden"
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump({"wheelsOnTheRail": 3, "smallWheelInTheHand": 1, "degreesInOneExposure": {n: t for n, _, t in WHEELS}, "partSeen": seen, "size_px": [S.W, S.H]}, f, indent=1)
    print("ok:blockout", NAME)
