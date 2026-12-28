"""Block-outs for the classical theorems and the pages: one function a scene, every count asserted before it is drawn.

    blender-python lean/art/tools/blockout_classics.py OUT_DIR [scene ...]      # OUT_DIR/<scene>.png (1600x1000)

The figures are those of figures.py (working models, not canon), with leaf-shaped gills, eyebrows, a straight tunic and
a broader tail fin, because the image model copies the shapes it sees. Flat colours with outlines, no depth pass.
"""
import math
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bpy  # noqa: E402
from mathutils import Vector  # noqa: E402
import figures as F  # noqa: E402
import scene as S  # noqa: E402

args = sys.argv[sys.argv.index("--") + 1:] if "--" in sys.argv else sys.argv[1:]
OUT = args[0]
GREEN, GREEN_D, SAND, STONE = (0.42, 0.62, 0.32), (0.27, 0.46, 0.24), (0.86, 0.76, 0.58), (0.68, 0.67, 0.62)
YELLOW, ORANGE, BLOCK, BLOCK_D = (0.98, 0.8, 0.25), (0.93, 0.5, 0.2), (0.86, 0.68, 0.42), (0.75, 0.55, 0.32)
TEAL, GLASS, SKY, WICKER = (0.15, 0.5, 0.48), (0.8, 0.92, 0.94), (0.78, 0.9, 0.95), (0.72, 0.52, 0.3)


# ---------------------------------------------------------------- helpers
def poly(name, pts, color, thick=0.0):
    """A flat polygon through 3D points, optionally thickened."""
    me = bpy.data.meshes.new(name)
    me.from_pydata(pts, [], [list(range(len(pts)))])
    o = bpy.data.objects.new(name, me)
    bpy.context.scene.collection.objects.link(o)
    o.data.materials.append(S.mat(color))
    if thick:
        m = o.modifiers.new("t", "SOLIDIFY")
        m.thickness, m.offset = thick, 0
    return o


def tube(name, pts, r, color, taper=None):
    """A smooth tube through points; taper: list of radius factors."""
    cu = bpy.data.curves.new(name, "CURVE")
    cu.dimensions, cu.bevel_depth, cu.bevel_resolution, cu.use_fill_caps = "3D", r, 6, True
    sp = cu.splines.new("BEZIER")
    sp.bezier_points.add(len(pts) - 1)
    for i, (b, p) in enumerate(zip(sp.bezier_points, pts)):
        b.co, b.handle_left_type, b.handle_right_type = p, "AUTO", "AUTO"
        b.radius = taper[i] if taper else 1
    cu.materials.append(S.mat(color))
    o = bpy.data.objects.new(name, cu)
    bpy.context.scene.collection.objects.link(o)
    return o


def torus(name, loc, r, t, color, rot=(0, 0, 0)):
    bpy.ops.mesh.primitive_torus_add(location=loc, rotation=[math.radians(a) for a in rot], major_radius=r, minor_radius=t, major_segments=64, minor_segments=12)
    return S._finish(bpy.context.active_object, name, color)


def tla(loc, height=1.2, facing=0, aim_r=None, aim_l=None, tail=0, **pose):
    """Tlatoāni with detailed gills. aim_r / aim_l: (forward, out, down) rotations of the arms in degrees."""
    pose["tail"] = tail
    root = F.tlatoani(loc=loc, height=height, facing=facing, pose=pose)
    objs = bpy.data.objects
    for o in list(objs):
        n = o.name
        if n.startswith("tla-gill") and o.type == "MESH" or n.startswith(("tla-fin", "tla-hem", "tla-fret", "tla-belly", "tla-cheek", "tla-tunic", "tla-sleeve", "tla-blush", "tla-smile")):
            objs.remove(o, do_unlink=True)
    head, body = objs["tla-head"], objs["tla-body"]
    for side in (-1, 1):
        for k, ln in enumerate((0.25, 0.28, 0.23)):
            g = objs[f"tla-gill{side}{k}"]
            F.rod(f"tla-g{side}{k}", g, (0, 0, 0), (side * ln, 0, 0.02), 0.03, 0.012, F.CORAL)
            F.blob(f"tla-l{side}{k}", g, (side * ln * 0.62, 0.004, 0.015), (ln * 0.62, 0.02, 0.078), F.CORAL)
            for i in range(4):                                  # a soft fringe along both edges, like barbs of a feather (canon 5)
                t = 0.35 + 0.15 * i
                edge = 0.078 * math.sqrt(max(0.0, 1 - ((t - 0.62) / 0.62) ** 2))   # the leaf's half-height at t
                for up in (-1, 1):
                    p0 = (side * ln * t, 0.006, 0.015 + up * edge * 0.7)
                    p1 = (side * ln * (t + 0.16), 0.006, 0.015 + up * (edge * 0.7 + 0.035))
                    F.rod(f"tla-fr{side}{k}{i}{up}", g, p0, p1, 0.016, 0.005, F.CORAL)
        F.rod(f"tla-brow{side}", head, (side * 0.125, -0.27, 0.135), (side * 0.185, -0.255, 0.125), 0.011, 0.009, (0.55, 0.25, 0.25))
    for i in range(12):                                     # a wide, calm smile
        a, b = [(-0.085 + 0.17 * k / 12) for k in (i, i + 1)]
        p = lambda x: (x, -0.302 + 0.5 * x * x, -0.115 + 5.5 * x * x)
        F.rod(f"tla-smile{i}", head, p(a), p(b), 0.006, 0.006, (0.35, 0.12, 0.14))
    # straight tunic to the knees with a teal hem of steps
    bpy.ops.mesh.primitive_cone_add(vertices=48, radius1=0.25, radius2=0.13, depth=0.5)
    t = S._finish(bpy.context.active_object, "tla-dress", F.CREAM)
    t.parent, t.location, t.scale = body, (0, -0.01, 0.47), (1, 0.85, 1)
    bpy.ops.mesh.primitive_cylinder_add(vertices=48, radius=0.256, depth=0.05)
    t = S._finish(bpy.context.active_object, "tla-hem2", F.TEAL)
    t.parent, t.location, t.scale = body, (0, -0.01, 0.235), (1, 0.85, 1)
    for k in range(14):
        a = 2 * math.pi * k / 14
        b = F.rbox(f"tla-step{k}", body, (0.245 * math.cos(a), -0.01 + 0.21 * math.sin(a), 0.275), (0.028, 0.008, 0.02), 0.002, F.TEAL)
        b.rotation_euler = (0, 0, a + math.pi / 2)
    for i in range(3):                                      # one tail, with one fin
        j = objs[f"tla-tail{i}"]
        F.blob(f"tla-f{i}", j, (0, 0.09, 0.05 - 0.01 * i), (0.012, 0.12, 0.1 - 0.02 * i), F.CORAL)
    for side, key in ((-1, "arm_r"), (1, "arm_l")):
        F.rod(f"tla-sl{side}", objs[f"tla-{key}"], (-side * 0.05, 0, 0.03), (side * 0.025, 0, -0.1), 0.075, 0.085, F.CREAM)
    for key, aim, side in (("arm_r", aim_r, -1), ("arm_l", aim_l, 1)):
        if aim:
            objs[f"tla-{key}"].rotation_euler = [math.radians(a) for a in (-aim[0], -side * aim[1], side * aim[2])]
    return root


def mac(loc, height=0.42, facing=0, aim_r=None, aim_l=None, prefix="mac", mood="happy", **pose):
    root = F.macron(prefix=prefix, loc=loc, height=height, facing=facing, pose=pose, mood=mood)
    for key, aim, side in (("arm_r", aim_r, -1), ("arm_l", aim_l, 1)):
        if aim:
            bpy.data.objects[f"{prefix}-{key}"].rotation_euler = [math.radians(a) for a in (-aim[0], -side * aim[1], side * aim[2])]
    return root


def hold(obj, joint, offset=(0, 0, 0)):
    """Puts an object, in world axes, at a hand."""
    bpy.context.view_layer.update()
    obj.location = bpy.data.objects[joint].matrix_world.translation + Vector(offset)
    return obj


HELD = {}                                                   # name of a part -> its arm: an arm of the exact layer stays apart from the body


def seamless(prefix):
    """Joins the parts of a figure that have the same colour, so that no outline runs across a face or a sleeve. An arm in HELD is joined only with itself."""
    groups = {}
    for o in list(bpy.data.objects):
        if o.name.startswith(prefix + "-") and o.type == "MESH":
            groups.setdefault((o.data.materials[0].name, HELD.get(o.name)), []).append(o)
    for key, parts in groups.items():
        bpy.ops.object.select_all(action="DESELECT")
        for o in parts:
            o.select_set(True)
        bpy.context.view_layer.objects.active = parts[0]
        if len(parts) > 1:
            bpy.ops.object.convert(target="MESH")
            bpy.ops.object.join()


def holding(prefix, side):
    """Makes the hand of a figure an object of its own, for the exact layer: a hand that holds a thing of the layer belongs into the layer too.

    side: -1 or 1, as in the names of the joints. Call it before `shot`; returns the name of the object."""
    new = f"hold-{prefix}{side}"
    kinds = tuple(f"{prefix}-{k}{side}" for k in ("mitt", "palm", "finger", "thumb"))
    parts = [o for o in bpy.data.objects if o.type == "MESH" and o.name.startswith(kinds)]
    assert parts, "the figure has this hand"
    for i, o in enumerate(parts):
        o.name = f"{new}-{i}"
    seamless(new)
    left = [o for o in bpy.data.objects if o.name.startswith(new + "-")]
    assert len(left) == 1, "one hand, one colour"
    left[0].name = new
    return new


def shot(name, loc, target, lens=35, shadows=True):
    S._cam = None if S._cam and S._cam.name not in bpy.data.objects else S._cam
    S.camera(loc, target, lens)
    seamless("tla")
    seamless("mac")
    for m in bpy.data.materials:                            # the palettes are written in sRGB; Workbench wants linear
        c = m.diffuse_color
        m.diffuse_color = (*[v ** 2.2 for v in c[:3]], 1)
    sc = bpy.context.scene
    sc.world = sc.world or bpy.data.worlds.new("world")
    sc.render.engine = "BLENDER_WORKBENCH"
    sc.view_settings.view_transform = "Standard"
    sh = sc.display.shading
    sh.type, sh.light, sh.color_type = "SOLID", "FLAT", "MATERIAL"
    sh.show_shadows, sh.shadow_intensity, sh.show_cavity, sh.show_object_outline = shadows, 0.3, True, True
    sh.object_outline_color = (0.12, 0.07, 0.05)
    sh.background_type, sh.background_color = "VIEWPORT", [v ** 2.2 for v in SKY]
    sc.render.image_settings.file_format = "PNG"
    sc.render.filepath = os.path.join(OUT, f"{name}.png")
    bpy.ops.render.render(write_still=True)


def start(room=True):
    S.reset()
    S._cam = None
    if room:
        S.greenhouse()
        back_plants()                                       # a fuller greenhouse paints richer (plan/art-pipeline.md)


def block(name, loc, s=0.12, color=BLOCK, rot=(0, 0, 0)):
    return S.box(name, loc, (s, s, s), color, rot=rot, bevel=0.012)


# ---------------------------------------------------------------- scenes
def zeta_classical_zero_free():
    start()
    x0, x1, top, y = -0.72, 0.62, 3.2, 0.5
    width = lambda h: 0.46 / math.log(3.0 + 6.5 * h)       # c / log t: thinner with the height, never 0
    hs = [i * top / 60 for i in range(61)]
    ws = [width(h) for h in hs]
    assert all(b < a for a, b in zip(ws, ws[1:])) and ws[-1] > 0.1, "the strip thins and never vanishes"
    S.box("frame", ((x0 + x1) / 2, y + 0.06, top / 2), (x1 - x0 + 0.12, 0.1, top), S.WOOD, bevel=0)
    poly("bare", [(x0, y, 0), (x1, y, 0), (x1, y, top), (x0, y, top)], SAND)
    poly("green", [(x0, y - 0.01, 0), *[(x1 - w, y - 0.01, h) for w, h in zip(ws, hs)], (x0, y - 0.01, top)], GREEN_D)
    rnd, flowers = random.Random(5), []
    for i in range(420):                                    # leaves, all to the left of the strip
        h, r = rnd.uniform(0, 2.9), rnd.uniform(0.04, 0.075)
        x = rnd.uniform(x0 + r, x1 - width(h) - r)
        o = S.sphere(f"lf{i}", (x, y - 0.03, h), (r, 0.02, r * 0.5), GREEN if i % 3 else GREEN_D)
        o.rotation_euler = (0, rnd.uniform(0, 3), 0)
    for h, fx in ((0.35, 0.3), (0.62, 0.62), (0.92, 0.4), (1.2, 0.72), (1.45, 0.35), (1.7, 0.58), (1.95, 0.4), (2.2, 0.66)):
        x = x0 + fx * (x1 - width(h) - x0 - 0.1)
        assert x + 0.05 < x1 - width(h), "no flower in the strip"
        flowers.append(x)
        for k in range(5):
            a = k * 2 * math.pi / 5
            S.sphere(f"fl{h}{k}", (x + 0.035 * math.cos(a), y - 0.07, h + 0.035 * math.sin(a)), (0.03, 0.015, 0.03), (0.98, 0.95, 0.9))
        S.sphere(f"fc{h}", (x, y - 0.09, h), (0.02,) * 3, YELLOW)
    lx = x1 + 0.3                                           # a stepladder with Mācron
    for sx in (-0.16, 0.16):
        S.capsule(f"ls{sx}", (lx + sx * 1.3, y - 0.25, 0), (lx + sx, y, 1.0), 0.022, S.WOOD)
    for k in range(4):
        S.box(f"rung{k}", (lx, y - 0.22 + 0.06 * k, 0.2 + 0.22 * k), (0.38, 0.06, 0.03), S.WOOD)
    S.box("ltop", (lx, y - 0.02, 1.02), (0.4, 0.3, 0.04), S.WOOD)
    mac((lx, y - 0.05, 1.04), 0.5, facing=-40, aim_r=(75, 10, 25), aim_l=(10, 15, 0))
    tla((-1.12, -0.05, 0), 1.25, facing=38, aim_l=(75, 10, 20), tail=-35, head_tilt=-6)
    shot("zeta-classical-zero-free", (0, -5.6, 1.18), (0, 0, 1.08), 56)


def mertens_third():
    start()
    TOP = S.bench(0.6, (2.7, 0.8), y=-0.1)
    primes, left, v = (2, 3, 5, 7, 11), [], 1.0
    for p in primes:
        v *= 1 - 1 / p
        left.append(v)
    drops = [a - b for a, b in zip([1.0] + left, left)]
    assert all(b < a for a, b in zip(drops, drops[1:])) and left[-1] > 0.2, "each takes away less, and something is left"
    H, R = 0.36, 0.115
    for i, v in enumerate(left):
        x = -0.72 + i * 0.36
        S.cyl(f"seed{i}", (x, -0.12, TOP + 0.01 + v * H / 2), R * 0.93, v * H, YELLOW)
        for z in (0.012, H):
            torus(f"jr{i}{z}", (x, -0.12, TOP + z), R, 0.008, GLASS)
        for sx in (-1, 1):
            S.capsule(f"jw{i}{sx}", (x + sx * R, -0.12, TOP), (x + sx * R, -0.12, TOP + H), 0.007, GLASS)
        z = TOP + 0.5                                      # the sieve above it, on a wooden rail
        S.cyl(f"sv{i}", (x, -0.12, z), 0.145, 0.075, S.WOOD_D)
        S.cyl(f"sm{i}", (x, -0.12, z + 0.038), 0.125, 0.006, (0.85, 0.85, 0.8))
        for a in range(-2, 3):
            S.capsule(f"w{i}{a}", (x + a * 0.045, -0.12 - 0.115, z + 0.043), (x + a * 0.045, -0.12 + 0.115, z + 0.043), 0.003, (0.45, 0.45, 0.42))
        S.capsule(f"arm{i}", (x, 0.02, z), (x, 0.26, z), 0.014, S.WOOD)
    S.box("rail", (0, 0.27, TOP + 0.5), (1.9, 0.05, 0.06), S.WOOD)
    for x in (-0.93, 0.93):
        S.box(f"rp{x}", (x, 0.27, TOP + 0.26), (0.05, 0.05, 0.52), S.WOOD)
    mac((-1.08, -0.15, TOP), 0.42, facing=35, aim_l=(95, 10, 0), aim_r=(20, 10, 0))
    tla((1.42, 0.55, 0.1), 1.25, facing=-38, aim_r=(75, 5, 10), tail=40)
    shot("mertens-third", (0.15, -3.9, 1.65), (0.17, 0, 0.88), 40)


def home():
    start()
    TOP = S.bench(0.6, (2.7, 1.0))
    s, n, heights = 0.14, 0, (2, 4, 5, 3, 3)
    for c, h in enumerate(heights):                         # a small tower: every block stands on the bench or on another block
        for r in range(h):
            block(f"b{c}{r}", (-0.36 + c * s, -0.05, TOP + s * (r + 0.5)), s * 0.985, BLOCK if (c + r) % 2 else BLOCK_D)
            n += 1
    assert n == 17
    for i, (x, y) in enumerate(((-1.1, -0.3), (-0.92, -0.36), (-0.98, -0.16))):
        block(f"wait{i}", (x, y, TOP + s / 2), s * 0.985, BLOCK, rot=(0, 0, 20 * i))
    mac((-0.36 + 4 * s, -0.05, TOP + 3 * s), 0.42, facing=-32, aim_r=(60, 0, 25), aim_l=(10, 15, 0))      # beside the next free place
    tla((-1.0, 0.72, 0.1), 1.3, facing=25, aim_r=(80, 0, -32), aim_l=(80, 0, -32))
    block("test", (-0.83, 0.33, 0.8), s * 1.1, BLOCK, rot=(10, 12, 20))
    shot("home", (-0.15, -3.4, 1.62), (-0.15, 0, 0.95), 42)


def review():
    start()
    TOP = S.bench(0.55, (2.3, 0.8), y=-0.1)
    for z in (0.95, 1.32):                                 # the shelf of blocks that wait
        S.box(f"shelf{z}", (0.92, 0.75, z), (0.95, 0.24, 0.04), S.WOOD)
    for x in (0.45, 1.39):
        S.box(f"sside{x}", (x, 0.75, 0.85), (0.05, 0.24, 1.7), S.WOOD_D)
    n = 0
    for z, xs in ((0.97, (0.6, 0.79, 0.98, 1.2)), (1.34, (0.62, 0.84, 1.06, 1.23))):
        for x in xs:
            block(f"w{n}", (x, 0.72, z + 0.07), 0.14, BLOCK if n % 2 else BLOCK_D, rot=(0, 0, 9 * (n % 3) - 9))
            n += 1
    assert n == 8, "eight blocks wait, all plain"
    tla((-0.38, 0.42, 0.12), 1.3, facing=4, aim_r=(88, 8, 5), aim_l=(35, 14, 0))
    g = torus("lens", (0, 0, 0), 0.13, 0.018, S.WOOD_D, rot=(90, 0, 0))
    hold(g, "tla-hand-1", (-0.03, -0.05, 0.22))
    c = g.location.copy()
    S.sphere("glass", c, (0.125, 0.008, 0.125), GLASS)
    S.capsule("handle", c + Vector((0, 0, -0.13)), c + Vector((0.02, 0, -0.3)), 0.02, S.WOOD_D)
    mac((0.38, -0.22, TOP), 0.5, facing=-4, aim_r=(82, -16, 0), aim_l=(82, -16, 0))
    hold(block("shown", (0, 0, 0), 0.15, BLOCK, rot=(8, 0, 24)), "mac-hand_r", (0.09, -0.08, -0.01))
    shot("review", (0, -3.3, 1.42), (0.1, 0, 0.93), 42)


def basket(name, x, y, z, r, h):
    bpy.ops.mesh.primitive_cone_add(vertices=48, radius1=0.78 * r, radius2=r, depth=h, location=(x, y, z + h / 2))
    S._finish(bpy.context.active_object, name, WICKER)
    for k in range(3):
        torus(f"{name}w{k}", (x, y, z + h * (0.25 + 0.3 * k)), r * (0.84 + 0.066 * k * 1), 0.012, S.WOOD)
    torus(f"{name}rim", (x, y, z + h), r, 0.022, S.WOOD_D)
    pts = [(x + r * math.cos(a), y, z + h + 1.0 * r * math.sin(a)) for a in [math.pi * i / 8 for i in range(9)]]
    tube(f"{name}han", pts, 0.016, S.WOOD_D)


def findings():
    start()
    TOP = S.bench(0.6, (2.7, 0.9))
    theirs, ours = (-0.56, -0.1), (0.56, -0.1)
    R, h = 0.27, 0.24
    assert ours[0] - theirs[0] > 2 * R + 0.5, "the baskets stand clearly apart"
    for nm, (x, y), col in (("them", theirs, ORANGE), ("us", ours, TEAL)):
        basket(nm, x, y, TOP, R, h)
        k = 0
        for ring, cnt in ((0.17, 7), (0.0, 1)):
            for i in range(cnt):
                a = 2 * math.pi * i / cnt
                S.sphere(f"{nm}{k}", (x + ring * math.cos(a), y + ring * math.sin(a), TOP + h + (0.03 if ring else 0.09)), (0.078,) * 3, col)
                k += 1
        assert k == 8, "one colour a basket, none mixed, none loose"
    tla((0.0, 0.62, 0.1), 1.3, facing=-6, aim_r=(60, 28, 0), aim_l=(60, 28, 0))
    mac((0.0, -0.22, TOP), 0.38, facing=35, aim_l=(80, 10, 0), aim_r=(10, 12, 0), mood="curious")
    shot("findings", (0, -3.5, 1.72), (0, 0, 0.93), 42)


def graph():
    start(False)
    S.box("floor", (0, 1.5, -0.03), (16, 12, 0.02), (0.88, 0.82, 0.68), bevel=0)
    S.box("wall", (0, 3.6, 1.8), (16, 0.05, 3.6), S.WALL, bevel=0)
    pots = {0: (-0.05, -0.75), 1: (-0.95, 0.05), 2: (0.95, 0.0), 3: (-1.6, 1.15), 4: (-0.6, 1.3), 5: (0.55, 1.25), 6: (1.6, 1.15)}
    edges = [(0, 1), (0, 2), (1, 3), (1, 4), (2, 5), (2, 6)]
    seen = {0}
    for a, b in edges:
        assert a in seen
        seen.add(b)
    assert seen == set(pots) and len(edges) == len(pots) - 1, "every pot is joined, by exactly one way"
    R, h = 0.2, 0.26
    base = {i: 0.4 if i > 2 else 0.0 for i in pots}         # the four behind stand on a low bench
    S.box("low-bench", (0, 1.2, 0.36), (4.1, 0.62, 0.08), S.WOOD)
    for lx in (-1.9, -0.65, 0.65, 1.9):
        S.box(f"lbl{lx}", (lx, 1.0, 0.16), (0.09, 0.09, 0.32), S.WOOD_D)
    for i, (x, y) in pots.items():
        S.pot(f"p{i}", x, y, base[i], R, h)
        for k in range(7):
            a = 2 * math.pi * k / 7
            tube(f"lf{i}{k}", [(x + q * math.cos(a), y + q * math.sin(a), base[i] + h + dz) for q, dz in ((0, 0), (0.1, 0.16), (0.2, 0.17))], 0.022, GREEN, [1, 0.8, 0.2])
    for a, b in edges:                                      # a root arches from pot to pot
        (xa, ya), (xb, yb) = pots[a], pots[b]
        f = lambda t, z: (xa + (xb - xa) * t, ya + (yb - ya) * t, z)
        za, zb = base[a], base[b]
        tube(f"root{a}{b}", [f(0.12, za + h), f(0.27, za + 0.27), f(0.5, 0.17 + zb * 0.75), f(0.73, zb + 0.27), f(0.88, zb + h)], 0.045, GREEN_D)
    x, y = [(pots[0][k] + pots[2][k]) / 2 for k in (0, 1)]
    mac((x, y, 0.2), 0.5, facing=28, aim_r=(0, 65, 0), aim_l=(0, 65, 0))
    shot("graph", (0, -3.7, 2.2), (0, 0.2, 0.42), 40)


def meadow(water=None):
    """Outdoors: grass to the horizon, soft hills, no greenhouse."""
    start(False)
    S.box("ground", (0, 20, -0.03), (90, 60, 0.02), water or (0.62, 0.76, 0.45), bevel=0)
    for i, (x, r, c) in enumerate(((-16, 9, (0.55, 0.7, 0.45)), (2, 12, (0.6, 0.75, 0.52)), (18, 10, (0.52, 0.68, 0.45)))):
        S.sphere(f"hill{i}", (x, 44, -1.2), (r, 4, 3.6), c)


def liouville_space():
    meadow(water=(0.5, 0.78, 0.8))
    for i in range(6):                                      # equal posts, each with its ring at the same height
        x, y = -0.6 + 0.42 * i, 0.1 + 1.15 * i           # clear of the axolotl: all six are seen
        S.cyl(f"post{i}", (x, y, 0.2), 0.05, 0.44, S.WOOD)
        S.cyl(f"ring{i}", (x, y, 0.16), 0.056, 0.05, (0.97, 0.95, 0.9))
    S.box("pier", (-1.1, -1.15, 0.05), (1.5, 0.9, 0.1), S.WOOD)
    tla((-0.95, -0.95, 0.1), 0.9, facing=42, aim_l=(60, 8, 10), tail=-35)
    S.sphere("pad", (0.55, -0.55, -0.01), (0.27, 0.22, 0.02), GREEN)
    mac((0.55, -0.55, 0.01), 0.42, facing=-20, aim_r=(25, 45, 0), aim_l=(25, 45, 0), mood="curious")
    shot("liouville-space", (0, -4.0, 1.35), (-0.05, 0, 0.42), 40)


def loomis_whitney():
    start(False)
    s, n = 0.24, 3
    body = {(0, 0, 0), (1, 0, 0), (2, 0, 0), (0, 1, 0), (1, 1, 0), (0, 0, 1), (1, 0, 1), (0, 0, 2)}
    sh = [{(b, c) for a, b, c in body}, {(a, c) for a, b, c in body}, {(a, b) for a, b, c in body}]
    assert len(body) ** 2 <= len(sh[0]) * len(sh[1]) * len(sh[2]), "Loomis and Whitney"
    o, L, d = 0.52, 1.75, (0.4, 0.43, 0.5)                  # the body hangs clear of the three walls
    S.box("fl", (L / 2, -L / 2, -0.02), (L, L, 0.04), (0.93, 0.88, 0.76), bevel=0)
    S.box("wx", (-0.02, -L / 2, L / 2), (0.04, L, L), (0.97, 0.94, 0.85), bevel=0)
    S.box("wy", (L / 2, 0.02, L / 2), (L, 0.04, L), (0.95, 0.91, 0.8), bevel=0)
    for a, b, c in body:                                    # x away from the left wall, y towards us from the back wall
        S.box(f"c{a}{b}{c}", (o + (a + 0.5) * s, -o - (b + 0.5) * s, o + (c + 0.5) * s), (s, s, s), ORANGE, bevel=0.008)
    q = lambda name, f: poly(name, [f(0, 0), f(1, 0), f(1, 1), f(0, 1)], d)
    for b, c in sh[0]:
        q(f"sx{b}{c}", lambda u, v: (0.004, -o - (b + u) * s, o + (c + v) * s))
    for a, c in sh[1]:
        q(f"sy{a}{c}", lambda u, v: (o + (a + u) * s, -0.004, o + (c + v) * s))
    for a, b in sh[2]:
        q(f"sz{a}{b}", lambda u, v: (o + (a + u) * s, -o - (b + v) * s, 0.004))
    S.capsule("string", (o + s / 2, -o - s / 2, o + 3 * s), (o + s / 2, -o - s / 2, 3.4), 0.007, S.WOOD_D)
    S.box("room", (0, 6, -0.06), (30, 40, 0.02), S.FLOOR, bevel=0)
    mac((0.22, -1.5, 0.0), 0.45, facing=40, aim_l=(110, 5, 10), aim_r=(10, 12, 0))
    tla((2.2, -0.75, -0.05), 1.15, facing=-32, aim_r=(75, 8, 10), tail=25)
    shot("loomis-whitney", (3.1, -4.3, 2.35), (0.85, -0.8, 0.72), 42, shadows=False)   # only the three computed shadows
    print("cubes", len(body), "shadows", [len(x) for x in sh])


def polya_vinogradov():
    """A stretch of a character, not a whole period: over a period the walk retraces its steps or passes its start halfway.
    The board faces the camera squarely, so all steps have the same length in the picture too."""
    start()
    q, log, v = 61, {}, 1
    for k in range(q - 1):                                  # the cubic character mod 61 that sends 2 to a third of a turn
        log[v] = k
        v = v * 2 % q
    assert len(log) == q - 1
    P = [(0.0, 0.0)]
    for m in range(4, 13):                                  # its values at 4, 5, ..., 12 add up to 0
        a = 2 * math.pi * log[m] / 3
        P.append((P[-1][0] + math.cos(a), P[-1][1] + math.sin(a)))
    n = len(P) - 1
    assert n == 9 and math.hypot(*P[n]) < 1e-9, "the walk ends where it began"

    def away(a, b, c, d):                                   # the distance of two steps that do not follow each other
        return min(math.dist([a[0] + (b[0] - a[0]) * i / 20, a[1] + (b[1] - a[1]) * i / 20],
                             [c[0] + (d[0] - c[0]) * k / 20, c[1] + (d[1] - c[1]) * k / 20]) for i in range(21) for k in range(21))
    assert all(away(P[i], P[i + 1], P[k], P[k + 1]) > 0.8 for i in range(n) for k in range(i + 2, n) if (i, k) != (0, n - 1)), "one simple loop"
    mx, mz = -0.75, 0.43                                    # the middle of the loop
    ring = max(math.dist(p, (mx, mz)) for p in P) + 0.35
    assert all(math.dist(p, (mx, mz)) < ring for p in P), "the walk stays inside the ring"
    R, cx, cz, y = 0.8, 0.3, 0.98, 0.3
    step = R / ring
    at = lambda x, z, d: (cx + step * (x - mx), y - d, cz + step * (z - mz))
    S.cyl("board", (cx, y + 0.04, cz), R + 0.03, 0.06, (0.95, 0.88, 0.7), verts=96).rotation_euler = (math.pi / 2, 0, 0)
    torus("ring", (cx, y, cz), R, 0.032, S.WOOD_D, rot=(90, 0, 0))
    for e in (-1, 1):
        S.box(f"foot{e}", (cx + 0.45 * e, y + 0.1, 0.12), (0.09, 0.3, 0.36), S.WOOD_D)
    for i, (a, b) in enumerate(zip(P, P[1:])):              # each head touches the next tail; where two follow in a line, they overlap by a hair
        u = (b[0] - a[0], b[1] - a[1])
        before = (a[0] - P[i - 1][0], a[1] - P[i - 1][1]) if i else (0, 0)
        t0 = -0.05 if math.dist(u, before) < 1e-9 else 0
        pt = lambda t, w: at(a[0] + u[0] * t - u[1] * w, a[1] + u[1] * t + u[0] * w, 0.012 + 0.002 * i)
        poly(f"st{i}", [pt(t0, 0.05), pt(0.72, 0.05), pt(0.72, 0.15), pt(1, 0), pt(0.72, -0.15), pt(0.72, -0.05), pt(t0, -0.05)], TEAL, 0.0015)
    S.sphere("start", at(0, 0, 0.04), (0.045, 0.02, 0.045), ORANGE)
    S.cyl("stool", (1.45, 0.1, 0.4), 0.2, 0.05, S.WOOD, verts=48)
    for e in (-1, 1):
        S.capsule(f"leg{e}", (1.45 + 0.17 * e, 0.1, 0), (1.45 + 0.12 * e, 0.1, 0.4), 0.022, S.WOOD)
    mac((1.45, 0.05, 0.43), 0.46, facing=-35, aim_r=(75, 5, 15), aim_l=(20, 15, 0))
    tla((-1.2, 0.0, 0), 1.2, facing=32, aim_l=(75, 5, 15), tail=-30)
    shot("polya-vinogradov", (0.05, -4.2, 0.98), (0.05, 0, 0.98), 40)


def zeta_zeros_near_height():
    start()
    y, hs, h = 0.4, [], 0.28
    k = 1
    while h < 3.0:                                          # the higher, the closer, but only slowly
        hs.append(h)
        k += 1
        h += 0.42 / math.log(1.8 + 0.6 * k)
    gaps = [b - a for a, b in zip(hs, hs[1:])]
    assert all(b < a for a, b in zip(gaps, gaps[1:])) and gaps[-1] > 0.12, "they come closer slowly and never crowd"
    S.box("mast", (0, y + 0.05, 1.7), (0.07, 0.07, 3.6), S.WOOD)
    for i, h in enumerate(hs):
        S.sphere(f"lamp{i}", (0, y - 0.05, h), (0.06, 0.06, 0.06), YELLOW)
    lo, hi = 1.40, 2.15
    inside = [h for h in hs if lo + 0.06 < h < hi - 0.06]
    assert len(inside) == sum(lo - 0.07 < h < hi + 0.07 for h in hs) == 3, "three lamps in the frame, none on its edge"
    for z in (lo, hi):
        S.box(f"fh{z}", (0.0, y - 0.12, z), (0.86, 0.05, 0.05), TEAL)
    for x in (-0.43, 0.43):
        S.box(f"fv{x}", (x, y - 0.12, (lo + hi) / 2), (0.05, 0.05, hi - lo + 0.05), TEAL)
    lx = 0.72
    for sx in (-0.16, 0.16):
        S.capsule(f"ls{sx}", (lx + sx * 1.3, y - 0.25, 0), (lx + sx, y, 1.0), 0.022, S.WOOD)
    for k in range(4):
        S.box(f"rung{k}", (lx, y - 0.22 + 0.06 * k, 0.2 + 0.22 * k), (0.38, 0.06, 0.03), S.WOOD)
    S.box("ltop", (lx, y - 0.02, 1.02), (0.4, 0.3, 0.04), S.WOOD)
    mac((lx + 0.02, y - 0.08, 1.04), 0.5, facing=-40, aim_r=(80, 5, 30), aim_l=(20, 15, 0))
    tla((-0.92, -0.05, 0), 1.25, facing=38, aim_l=(85, 10, 20), tail=-35, head_tilt=-6)
    print("lamps", len(hs), [round(h, 2) for h in hs])
    shot("zeta-zeros-near-height", (0, -5.6, 1.18), (0, 0, 1.08), 56)


def mertens_first():
    meadow()
    primes, kx, kz = [2, 3, 5, 7, 11, 13, 17, 19], 0.13, 0.5
    X = lambda x: -1.35 + kx * x
    total, gaps = 0.0, []
    for p, nx in zip(primes, primes[1:] + [22]):            # a step at each prime, as high as log p / p
        gaps.append(math.log(p) - total)
        total += math.log(p) / p
        gaps.append(math.log(p) - total)
        S.box(f"st{p}", ((X(p) + X(nx)) / 2, 0, total * kz / 2), (X(nx) - X(p) - 0.004, 0.5, total * kz), STONE if primes.index(p) % 2 else SAND, bevel=0.008)
    assert min(gaps) > 0.3 and max(gaps) < 1.2, "the rope stays above the steps, and close"
    pts = [(X(2 + 20 * i / 24), 0.3, kz * math.log(2 + 20 * i / 24)) for i in range(25)]
    tube("rope", pts, 0.022, (0.8, 0.25, 0.35))
    for i in (0, 6, 12, 18, 24):
        S.capsule(f"rp{i}", (pts[i][0], 0.3, 0), pts[i], 0.018, S.WOOD_D)
    mac((X(12), -0.02, kz * sum(math.log(p) / p for p in (2, 3, 5, 7, 11))), 0.42, facing=62, aim_r=(25, 15, 0), aim_l=(-25, 15, 0))
    tla((-1.4, -0.45, 0), 1.0, facing=35, aim_l=(70, 8, 10), tail=-35)
    shot("mertens-first", (-0.12, -4.4, 1.35), (-0.17, 0, 0.7), 40)


def mertens_second():
    meadow()
    primes, w, kz, z = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29], 0.3, 0.8, 0.0
    ups = [kz / p for p in primes]
    assert all(b < a for a, b in zip(ups, ups[1:])) and min(ups) > 0, "every step is lower than the last, none is flat"
    tops = []
    for i, u in enumerate(ups):
        z += u
        tops.append(z)
        S.box(f"st{i}", (-0.95 + w * i, 0.1, z / 2), (w * 0.99, 0.7, z), STONE if i % 2 else SAND, bevel=0.01)
    mac((-0.95 + w * 4, 0.0, tops[4]), 0.45, facing=62, aim_r=(30, 15, 0), aim_l=(-30, 15, 0))
    tla((-1.42, -0.5, 0), 1.05, facing=42, aim_l=(70, 8, 10), tail=-35)
    shot("mertens-second", (-0.2, -4.2, 1.35), (-0.24, 0, 0.72), 40)


def ns_clay_definitions():
    start()
    TOP = S.bench(0.5, (2.5, 0.8), y=0.0)
    s, x0 = 0.44, -0.44
    for i in range(2):
        for j in range(2):                                  # four equal boxes with the same arrow in the same place
            cx, cz = x0 + (i + 0.5) * s, TOP + (j + 0.5) * s
            S.box(f"back{i}{j}", (cx, 0.2, cz), (s, 0.01, s), (0.78, 0.92, 0.93), bevel=0)
            for e in (-1, 1):
                S.box(f"h{i}{j}{e}", (cx, 0.0, cz + e * (s / 2 - 0.012)), (s, 0.42, 0.024), S.WOOD, bevel=0.004)
                S.box(f"v{i}{j}{e}", (cx + e * (s / 2 - 0.012), 0.0, cz), (0.024, 0.42, s), S.WOOD, bevel=0.004)
            A = Vector((cx - 0.09, -0.02, cz - 0.05))
            u = Vector((0.93, 0, 0.37)).normalized()
            wv = Vector((-u.z, 0, u.x))
            g = [(0, 0.022), (0.13, 0.022), (0.13, 0.06), (0.22, 0), (0.13, -0.06), (0.13, -0.022), (0, -0.022)]
            poly(f"ar{i}{j}", [A + u * a + wv * b for a, b in g], TEAL, 0.03)
    mac((0.78, -0.1, TOP), 0.45, facing=-48, aim_r=(75, 8, 10), aim_l=(20, 15, 0), mood="curious")
    tla((-1.12, 0.42, 0.05), 1.2, facing=30, aim_l=(65, 5, 25), tail=-30)
    shot("ns-clay-definitions", (-0.12, -3.5, 1.35), (-0.17, 0, 0.83), 41)


def heap(name, x, y, A, w, color, z=0.0):
    """A heap of sand A exp(-r^2 / 2 w^2); its volume is 2 pi A w^2."""
    n, m, vs, fs = 40, 48, [(0, 0, A)], []
    for i in range(1, n + 1):
        r = 2.7 * w * i / n
        vs += [(r * math.cos(2 * math.pi * j / m), r * math.sin(2 * math.pi * j / m), A * math.exp(-r * r / 2 / w / w)) for j in range(m)]
    fs += [(0, 1 + j, 1 + (j + 1) % m) for j in range(m)]
    fs += [(1 + (i - 1) * m + j, 1 + i * m + j, 1 + i * m + (j + 1) % m, 1 + (i - 1) * m + (j + 1) % m) for i in range(1, n) for j in range(m)]
    me = bpy.data.meshes.new(name)
    me.from_pydata(vs, [], fs)
    o = bpy.data.objects.new(name, me)
    bpy.context.scene.collection.objects.link(o)
    o.location = (x, y, z)
    return S._finish(o, name, color)


def ns_sobolev_six():
    """The bound is on the whole of |u|^6, not on the highest speed: a thin spike may be as high as it likes. No lid, no rope."""
    start()
    TOP = S.bench(0.5, (2.6, 0.9))
    A, w, R, H = 1.2, 0.029, 0.115, 0.22
    assert 2 * math.pi * A * w * w < math.pi * (0.9 * R) ** 2 * H, "all the sand of the spike fits into the cup"
    assert A > 5 * H and TOP + A > 1.3, "the spike is far higher than the cup, and higher than Tlatoani"
    heap("spike", 0.08, 0, A, w, SAND, TOP)
    cx, cy = 0.42, -0.2
    S.cyl("cup", (cx, cy, TOP + H / 2), R, H, TEAL, verts=48)
    S.cyl("cupin", (cx, cy, TOP + H), 0.9 * R, 0.006, (0.12, 0.3, 0.32), verts=48)
    torus("cuprim", (cx, cy, TOP + H), 0.95 * R, 0.01, TEAL)
    mac((0.72, -0.2, TOP), 0.46, facing=-30, aim_r=(55, 5, 15), aim_l=(20, 15, 0), mood="curious")
    tla((-0.95, 0.45, 0.0), 1.15, facing=35, aim_l=(95, 5, 15), tail=-30, head_tilt=-8)
    shot("ns-sobolev-six", (-0.05, -3.9, 1.5), (-0.05, 0, 0.98), 40)


def ns_ladyzhenskaya():
    start()
    TOP = S.bench(0.4, (2.9, 1.1))
    a, b = (0.17, 0.2), (0.68, 0.1)
    assert abs(a[0] * a[1] ** 2 - b[0] * b[1] ** 2) < 1e-9 and b[0] == 4 * a[0], "the same sand, four times as high"
    assert b[0] / b[1] > 7 * a[0] / a[1], "the tall heap has much steeper sides"
    heap("low", -0.36, -0.02, *a, SAND, TOP)
    heap("tall", 0.58, -0.02, *b, SAND, TOP)
    mac((0.95, -0.3, TOP), 0.42, facing=-28, aim_r=(130, 5, 15), aim_l=(20, 15, 0), mood="curious")
    tla((-1.12, 0.68, 0.05), 1.2, facing=35, aim_l=(60, 5, 15), tail=-30)
    shot("ns-ladyzhenskaya", (-0.05, -3.5, 1.3), (-0.1, 0, 0.8), 40)


def ribbon(name, f, t0, t1, w, z, color, n=60, thick=0.03):
    """A flat band of width w along the plane curve f(t)."""
    vs, fs = [], []
    for i in range(n + 1):
        t = t0 + (t1 - t0) * i / n
        p, q = Vector((*f(t), 0)), Vector((*f(t + 1e-3), 0))
        d = (q - p).normalized()
        m = Vector((-d.y, d.x, 0)) * w / 2
        vs += [(*(p + m).xy, z), (*(p - m).xy, z)]
        if i:
            k = 2 * i
            fs.append((k - 2, k - 1, k + 1, k))
    me = bpy.data.meshes.new(name)
    me.from_pydata(vs, [], fs)
    o = bpy.data.objects.new(name, me)
    bpy.context.scene.collection.objects.link(o)
    o.data.materials.append(S.mat(color))
    m = o.modifiers.new("t", "SOLIDIFY")
    m.thickness, m.offset = thick, 0
    return o


def smooth_extension():
    meadow()
    f = lambda t: (t, 0.32 * math.sin(1.5 * t + 0.4) + 0.02)
    cut, w = 0.0, 0.36                                     # one ribbon of one analytic curve, which only changes its colour
    ribbon("old", f, -2.3, cut, w, 0.02, STONE)
    ribbon("new", f, cut, 2.4, w, 0.02, (0.96, 0.86, 0.62))
    ribbon("line", f, cut - 0.012, cut + 0.012, w, 0.026, S.WOOD_D, n=2)
    px, py = f(1.05)
    mac((px, py, 0.03), 0.42, facing=60, aim_r=(20, 30, 0), aim_l=(-20, 30, 0))
    tla((-0.75, 0.75, 0), 1.05, facing=25, aim_l=(65, 8, 10), tail=-30)
    shot("smooth-extension", (0, -3.3, 2.0), (0.0, 0.12, 0.38), 45)


def ns_periodic_uniqueness():
    start()
    TOP = S.bench(0.55, (2.6, 1.05))
    g = lambda u: (0.17 * math.sin(2 * math.pi * u), 0.75 - 1.5 * u)
    for k, cx in enumerate((-0.42, 0.42)):                  # two equal boards, the same groove, the marble at the same place
        S.box(f"board{k}", (cx, -0.02, TOP + 0.03), (0.66, 0.9, 0.06), BLOCK)
        ribbon(f"groove{k}", lambda t: (cx + 0.17 * math.sin(2 * math.pi * t), 0.36 - 0.76 * t), 0, 1, 0.07, TOP + 0.068, S.WOOD_D, thick=0.012)
        S.sphere(f"m{k}", (cx + 0.17 * math.sin(2 * math.pi * 0.7), 0.36 - 0.76 * 0.7, TOP + 0.11), (0.06,) * 3, TEAL)
        S.cyl(f"st{k}", (cx, 0.33, TOP + 0.075), 0.05, 0.015, YELLOW)
    mac((0.98, -0.1, TOP), 0.45, facing=-50, aim_r=(70, 5, 15), aim_l=(20, 15, 0))
    tla((-0.05, 0.86, 0.1), 1.2, facing=0, aim_r=(55, 20, 0), aim_l=(55, 20, 0))
    shot("ns-periodic-uniqueness", (0, -3.0, 2.15), (0, 0.05, 0.77), 40)


def ns_square_blowup():
    meadow()
    X = lambda t: -1.0 + 1.5 * t
    pts = [(X(t), 0.0, 0.14 / (1 - t)) for t in [i / 40 * 0.955 for i in range(41)]]
    z = [p[2] for p in pts]
    assert all(b > a for a, b in zip(z, z[1:])) and z[-1] > 2.6 and pts[-1][0] < X(1) - 0.05, "it leaves the picture before the post"
    tube("vine", pts, 0.035, GREEN_D)
    for i in range(3, 40, 2):
        x, _, h = pts[i]
        for e in (-1, 1):
            o = S.sphere(f"vl{i}{e}", (x - 0.05 * e, -0.03, h + 0.05 * e), (0.065, 0.015, 0.035), GREEN)
            o.rotation_euler = (0, -0.6 * e, 0)
    S.cyl("post", (X(1) + 0.05, 0.0, 1.5), 0.04, 3.2, S.WOOD)
    S.pot("pot", X(0), 0, 0, 0.17, 0.2)
    mac((0.95, -0.2, 0), 0.5, facing=-40, aim_r=(120, 5, 15), aim_l=(20, 15, 0), head_tilt=-10)
    tla((-1.5, -0.25, 0), 1.0, facing=38, aim_l=(90, 5, 10), tail=-35)
    shot("ns-square-blowup", (-0.1, -4.3, 1.05), (-0.15, 0, 0.92), 40)


def swirl(name, cx, cy, z, R):
    """A round basin with a swirl; everything in it is a multiple of R."""
    S.cyl(name, (cx, cy, z + 0.12 * R), 1.0 * R, 0.24 * R, POTC, verts=64)
    S.cyl(name + "w", (cx, cy, z + 0.245 * R), 0.9 * R, 0.01, (0.45, 0.76, 0.8), verts=64)
    for k in range(3):
        g = lambda t, k=k: (cx + R * (0.1 + 0.72 * t) * math.cos(4.4 * t + 2.094 * k), cy + R * (0.1 + 0.72 * t) * math.sin(4.4 * t + 2.094 * k))
        ribbon(f"{name}s{k}", g, 0, 1, 0.09 * R, z + 0.25 * R + 0.012, (0.97, 0.98, 0.97), thick=0.006)


POTC = (0.8, 0.46, 0.3)


def ns_scaling():
    start()
    TOP = S.bench(0.5, (2.7, 1.2))
    big, small = 0.46, 0.23
    assert big == 2 * small, "the same swirl at half the size"
    swirl("big", -0.33, -0.02, TOP, big)
    swirl("small", 0.52, -0.02, TOP, small)
    mac((0.95, -0.15, TOP), 0.42, facing=-55, aim_r=(70, 5, 15), aim_l=(20, 15, 0))
    tla((-0.98, 0.78, 0.05), 1.15, facing=32, aim_l=(65, 5, 15), tail=-30)
    shot("ns-scaling", (-0.05, -3.1, 2.15), (-0.08, 0.05, 0.72), 40)


def ns_energy_cancellation():
    meadow()
    f = lambda t: (t, 0.16 * math.sin(1.7 * t) + 0.1)
    ribbon("river", f, -2.6, 2.6, 1.0, 0.0, (0.5, 0.78, 0.84), thick=0.01)
    patches = [(-0.95, 0.24, 0.24), (0.15, 0.36, 0.16), (1.2, 0.48, 0.12)]
    assert all(abs(a * b - 0.0576) < 1e-9 for _, a, b in patches), "the patch changes its shape and keeps its area"
    rnd = random.Random(3)
    for k, (t, a, b) in enumerate(patches):
        x, y = f(t)
        th = math.atan2(0.272 * math.cos(1.7 * t), 1)
        o = S.sphere(f"patch{k}", (x, y, 0.012), (a, b, 0.012), (0.95, 0.55, 0.62))
        o.rotation_euler = (0, 0, th)
        for i in range(14):                                 # fourteen petals in each
            r, u = math.sqrt((i + 0.5) / 14) * 0.85, 2.4 * i
            px, py = a * r * math.cos(u), b * r * math.sin(u)
            S.sphere(f"pet{k}{i}", (x + px * math.cos(th) - py * math.sin(th), y + px * math.sin(th) + py * math.cos(th), 0.026), (0.03, 0.022, 0.008), (0.99, 0.82, 0.85))
    mac((-0.25, -0.85, 0), 0.42, facing=15, aim_r=(60, 10, 10), aim_l=(20, 15, 0))
    tla((-0.45, 1.05, 0), 1.05, facing=12, aim_l=(60, 8, 10), tail=-30)
    shot("ns-energy-cancellation", (0, -3.4, 2.05), (0, 0.1, 0.32), 42)


# ---------------------------------------------------------------- the Erdős scenes, in the shared style (2026-12-24)
# Ported from blockout_erdos_1084.py and blockout_erdos_835.py, whose grey clay pass and older figures painted flat: the same
# counts, asserted the same way, with the shared figures, the flat-colour pass and more plants (plan/art-pipeline.md).
def back_plants(n=4, y=1.7):
    for i in range(n):
        x = -2.2 + i * 4.4 / max(1, n - 1)
        S.pot(f"backpot{i}", x, y, 0, 0.22, 0.34)
        S.sphere(f"backleaf{i}", (x, y, 0.5), (0.3, 0.3, 0.28), S.LEAF)


def erdos_1084_easy_upper_d2():
    """Seven pots packed tightly, one in the middle and six around, all touching: no room for an eighth."""
    start()
    TOP = S.bench(0.75, (2.2, 1.1))
    R, PH, CX, CY = 0.12, 0.15, -0.08, -0.05
    centres = [(CX, CY)] + [(CX + 2 * R * math.cos(math.radians(30 + 60 * k)), CY + 2 * R * math.sin(math.radians(30 + 60 * k))) for k in range(6)]
    for i, (x, y) in enumerate(centres):
        S.pot(f"pot{i}", x, y, TOP, R, PH)
    assert len(centres) == 7
    for i in range(1, 7):
        assert abs(math.dist(centres[0], centres[i]) - 2 * R) < 1e-9
        assert abs(math.dist(centres[i], centres[1 + i % 6]) - 2 * R) < 1e-9
    MX, MY = CX + 0.78, -0.12
    mac((MX, MY, TOP), 0.5, facing=-30, aim_r=(165, 0, 8), aim_l=(165, 0, -8), mood="puzzled")
    EZ = TOP + 0.5 + 0.06
    S.pot("pot-extra", MX, MY, EZ, R, PH)
    assert EZ > TOP + PH + 0.2 and math.dist((MX, MY), (CX, CY)) > 3 * R + 0.1
    tla((CX - 0.9, 0.55, 0.0), 1.45, facing=15, aim_l=(60, 5, 10), tail=25)
    shot("erdos-1084-easy-upper-d2", (0.0, -2.9, 2.2), (-0.05, 0.25, 0.95), 34)


def erdos_835():
    """Five seed trays of six seeds, each with its own ribbon; the sixth tray, held up, has none: every colour is used."""
    start()
    TOP = S.bench(0.75, (2.4, 1.1))
    RIBBONS = [(0.85, 0.2, 0.25), (0.95, 0.7, 0.15), (0.2, 0.55, 0.85), (0.55, 0.3, 0.75), (0.95, 0.5, 0.65)]
    TRAY, SEED, TW, TD, TH = (0.62, 0.42, 0.24), (0.95, 0.88, 0.55), 0.3, 0.2, 0.06

    def tray(name, x, y, z, ribbon):
        S.box(name, (x, y, z + TH / 2), (TW, TD, TH), TRAY, bevel=0.01)
        S.box(name + "-soil", (x, y, z + TH - 0.004), (TW - 0.03, TD - 0.03, 0.012), S.SOIL, bevel=0)
        n = 0
        for r in range(2):
            for c in range(3):
                S.sphere(f"{name}-seed{r}{c}", (x - TW / 3 + c * TW / 3, y - TD / 4 + r * TD / 2, z + TH + 0.012), (0.022, 0.016, 0.016), SEED)
                n += 1
        if ribbon:
            S.box(name + "-band", (x, y - TD / 2 - 0.004, z + TH / 2), (TW + 0.01, 0.012, 0.03), ribbon, bevel=0.004)
            for side in (-1, 1):
                S.sphere(f"{name}-bow{side}", (x + side * 0.03, y - TD / 2 - 0.02, z + TH / 2 + 0.01), (0.03, 0.012, 0.02), ribbon)
        return n

    spots = [(-0.42, -0.2), (-0.06, -0.2), (0.3, -0.2), (-0.24, 0.1), (0.12, 0.1)]
    seeds = [tray(f"tray{i}", x, y, TOP, c) for i, ((x, y), c) in enumerate(zip(spots, RIBBONS))]
    mac((-0.55, 0.4, TOP), 0.42, prefix="mac1", facing=10, aim_l=(70, 0, 10))
    mac((0.36, 0.4, TOP), 0.42, prefix="mac2", facing=-10, aim_r=(70, 0, 10))
    HX, HY = 0.7, 0.36
    mac((HX, HY, TOP), 0.42, prefix="mac3", facing=-25, aim_r=(165, 0, 8), aim_l=(165, 0, -8), mood="puzzled")
    seeds.append(tray("tray-held", HX, HY, TOP + 0.42 + 0.04, None))
    assert len(seeds) == 6 and len(set(seeds)) == 1 and len(RIBBONS) == 5, "six trays of six seeds; five ribbons, all used"
    tla((-1.15, 0.75, 0.0), 1.4, facing=15, aim_l=(150, 0, -10), tail=20)
    shot("erdos-835", (0.0, -2.95, 2.1), (0.0, 0.2, 0.92), 34)


SCENES = {k.replace("_", "-"): v for k, v in list(globals().items()) if callable(v) and getattr(v, "__module__", "") == __name__ and k in (
    "zeta_classical_zero_free", "mertens_third", "home", "review", "findings", "graph", "liouville_space", "loomis_whitney",
    "polya_vinogradov", "zeta_zeros_near_height", "mertens_first", "mertens_second", "ns_clay_definitions",
    "ns_sobolev_six", "ns_ladyzhenskaya", "smooth_extension", "ns_periodic_uniqueness", "ns_square_blowup", "ns_scaling", "ns_energy_cancellation", "erdos_1084_easy_upper_d2", "erdos_835")}
if __name__ == "__main__":
    os.makedirs(OUT, exist_ok=True)
    for name in args[1:] or list(SCENES):
        SCENES[name]()
        print("ok:blockout", name)
