"""Blender blockout for erdos-1084-easy-upper-d2: seven equal pots, six round the middle one.

Run headless with the bpy wheel (Python 3.13):
    python lean/art/tools/blockout_erdos_1084.py OUT_DIR [--size 1344x840]

Geometry is exact by construction: every pot has rim radius R; the six outer pots
sit at distance 2R from the middle one at 60-degree steps, so each touches the middle
pot and its two neighbours. Mācron holds an eighth pot of the same radius, lifted clear
of the ring. Writes clay.png (flat material colours, soft studio light) and depth.png.
"""
import math
import sys

import os

import bpy
from mathutils import Euler, Vector

args = sys.argv[sys.argv.index("--") + 1:] if "--" in sys.argv else sys.argv[1:]
OUT = args[0]
W, H = (int(v) for v in (args[args.index("--size") + 1] if "--size" in args else "1344x840").split("x"))
NEAR, FAR = 1.4, 5.5

PINK, CORAL, CREAM, TEAL = (0.953, 0.604, 0.604), (0.925, 0.435, 0.482), (0.937, 0.878, 0.769), (0.153, 0.427, 0.412)
SCREEN, CYAN, SHELL = (0.04, 0.05, 0.07), (0.25, 0.95, 0.9), (0.894, 0.831, 0.71)
WOOD, WOOD_D, POT, POT_RIM, SOIL = (0.55, 0.36, 0.2), (0.4, 0.25, 0.14), (0.78, 0.42, 0.26), (0.86, 0.52, 0.34), (0.3, 0.2, 0.13)
LEAF, GLASS, SKY, FLOOR = (0.35, 0.55, 0.3), (0.8, 0.9, 0.92), (0.82, 0.9, 0.86), (0.86, 0.8, 0.68)

bpy.ops.wm.read_factory_settings(use_empty=True)
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import figures  # noqa: E402  (lean/art/tools/figures.py)
scene = bpy.context.scene
_mats = {}


def mat(rgb):
    if rgb not in _mats:
        m = bpy.data.materials.new(f"m{len(_mats)}")
        m.diffuse_color = (*rgb, 1.0)
        _mats[rgb] = m
    return _mats[rgb]


def obj(op, name, loc, scale, color, rot=(0, 0, 0), smooth=True, **kw):
    op(**kw)
    o = bpy.context.active_object
    o.name, o.location, o.scale = name, loc, scale
    o.rotation_euler = Euler([math.radians(a) for a in rot])
    o.data.materials.append(mat(color))
    if smooth:
        for p in o.data.polygons:
            p.use_smooth = True
    return o


def box(name, loc, size, color, **kw):
    b = obj(bpy.ops.mesh.primitive_cube_add, name, loc, tuple(s / 2 for s in size), color, smooth=False, size=2, **kw)
    m = b.modifiers.new("bevel", "BEVEL")
    m.width, m.segments = 0.02 / min(b.scale), 3
    return b


def sphere(name, loc, radii, color, **kw):
    return obj(bpy.ops.mesh.primitive_uv_sphere_add, name, loc, radii, color, segments=32, ring_count=16, radius=1, **kw)


def cyl(name, loc, r, depth, color, **kw):
    return obj(bpy.ops.mesh.primitive_cylinder_add, name, loc, (r, r, depth / 2), color, vertices=48, radius=1, depth=2, **kw)


def capsule(name, p0, p1, r, color):
    p0, p1 = Vector(p0), Vector(p1)
    mid, d = (p0 + p1) / 2, p1 - p0
    c = cyl(name, mid, r, d.length, color)
    c.rotation_euler = d.to_track_quat("Z", "Y").to_euler()
    sphere(name + "-a", p0, (r,) * 3, color)
    sphere(name + "-b", p1, (r,) * 3, color)


def pot(name, x, y, z, R, h):
    """A terracotta pot: tapered body (bottom radius 0.72 R), rim band, soil disc."""
    bpy.ops.mesh.primitive_cone_add(vertices=64, radius1=0.72 * R, radius2=0.94 * R, depth=h, location=(x, y, z + h / 2))
    b = bpy.context.active_object
    b.name = name
    b.data.materials.append(mat(POT))
    for p in b.data.polygons:
        p.use_smooth = True
    cyl(name + "-rim", (x, y, z + h - 0.06 * h), R, 0.14 * h, POT_RIM)
    cyl(name + "-soil", (x, y, z + h - 0.06 * h), 0.86 * R, 0.15 * h, SOIL)


# ---------------------------------------------------------------- bench and the seven pots
TOP = 0.75
box("bench-top", (0, 0, TOP - 0.04), (3.6, 1.7, 0.08), WOOD)
for sx in (-1.6, 1.6):
    for sy in (-0.7, 0.7):
        box(f"leg{sx}{sy}", (sx, sy, TOP / 2 - 0.04), (0.1, 0.1, TOP - 0.08), WOOD_D)
box("floor", (0, 1.5, -0.01), (14, 10, 0.02), FLOOR)

R, PH = 0.12, 0.15                                # rim radius and pot height (seedling pots; Mācron is 32 cm)
CX, CY = -0.05, 0.0
centres = [(CX, CY)] + [(CX + 2 * R * math.cos(math.radians(30 + 60 * k)), CY + 2 * R * math.sin(math.radians(30 + 60 * k))) for k in range(6)]
for i, (x, y) in enumerate(centres):
    pot(f"pot{i}", x, y, TOP, R, PH)
for i in range(1, 7):                             # the contacts the mathematics needs
    d = math.dist(centres[0], centres[i])
    assert abs(d - 2 * R) < 1e-9, d

# ---------------------------------------------------------------- the characters (lean/art/tools/figures.py)
# Mācron stands on the bench right of the ring and lifts the eighth pot over his head, clear of the ring.
MX, MY = CX + 0.68, -0.1
mac = figures.macron(loc=(MX, MY, TOP), height=0.32, facing=-25, pose={"arms": "lift", "head_tilt": 8}, mood="puzzled")
bpy.context.view_layer.update()
EX, EY, EZ = MX, MY, TOP + 0.32 + 0.07             # the eighth pot rests on his raised mitts
pot("pot-extra", EX, EY, EZ, R, PH)
assert EZ > TOP + PH + 0.1                          # lifted clear: no contact with the ring
assert math.dist((EX, EY), (CX, CY)) > 3 * R + 0.05  # and beside it, not over a ring pot's rim
# Tlatoāni stands on the floor behind the bench, left; he leans in and points at the gap that is not there.
figures.tlatoani(loc=(CX - 0.9, 0.45, 0.0), height=1.7, facing=20, pose={"arm_l": "point", "head_tilt": -6, "gills": 1.1, "tail": 25})

# ---------------------------------------------------------------- greenhouse behind: posts, beam, hanging globes, plants
for x in (-2.6, 0.0, 2.6):
    box(f"post{x}", (x, 2.6, 1.8), (0.16, 0.16, 3.6), WOOD)
box("beam", (0, 2.6, 3.55), (5.6, 0.18, 0.18), WOOD)
box("wall", (0, 3.4, 1.8), (14, 0.05, 3.6), SKY)
for x, z in ((-1.9, 2.75), (-0.7, 3.0), (1.9, 2.85)):
    capsule(f"rope{x}", (x, 2.0, 3.55), (x, 2.0, z + 0.2), 0.006, WOOD_D)
    sphere(f"globe{x}", (x, 2.0, z), (0.2,) * 3, GLASS)
    sphere(f"tilla{x}", (x, 2.0, z - 0.06), (0.11, 0.11, 0.07), LEAF)
for x in (-2.3, 2.4):
    cyl(f"floorpot{x}", (x, 1.3, 0.22), 0.28, 0.44, POT)
    sphere(f"plant{x}", (x, 1.3, 0.75), (0.4, 0.4, 0.45), LEAF)

# ---------------------------------------------------------------- camera: a little above, centred on the ring
cam = bpy.data.objects.new("cam", bpy.data.cameras.new("cam"))
scene.collection.objects.link(cam)
scene.camera = cam
cam.location = (0.0, -2.2, 2.55)
cam.rotation_euler = (Vector((-0.1, 0.3, 0.95)) - cam.location).to_track_quat("-Z", "Y").to_euler()
cam.data.lens = 32

scene.render.resolution_x, scene.render.resolution_y = W, H
scene.render.image_settings.file_format = "PNG"
world = bpy.data.worlds.new("world")
scene.world = world

# clay: flat material colours, soft studio light, shadows and cavity
scene.render.engine = "BLENDER_WORKBENCH"
scene.view_settings.view_transform = "Standard"
sh = scene.display.shading
sh.type, sh.light, sh.color_type = "SOLID", "STUDIO", "MATERIAL"
sh.show_shadows = sh.show_cavity = True
sh.shadow_intensity = 0.35
sh.background_type, sh.background_color = "VIEWPORT", SKY
scene.render.filepath = f"{OUT}/clay.png"
bpy.ops.render.render(write_still=True)

# depth: white near, black far
scene.render.engine = "BLENDER_EEVEE"
m = bpy.data.materials.new("depth")
m.use_nodes = True
nt = m.node_tree
nt.nodes.clear()
cd, mr = nt.nodes.new("ShaderNodeCameraData"), nt.nodes.new("ShaderNodeMapRange")
mr.inputs["From Min"].default_value, mr.inputs["From Max"].default_value = NEAR, FAR
mr.inputs["To Min"].default_value, mr.inputs["To Max"].default_value = 1.0, 0.0
em, out = nt.nodes.new("ShaderNodeEmission"), nt.nodes.new("ShaderNodeOutputMaterial")
nt.links.new(cd.outputs["View Z Depth"], mr.inputs["Value"])
nt.links.new(mr.outputs["Result"], em.inputs["Color"])
nt.links.new(em.outputs["Emission"], out.inputs["Surface"])
for o in scene.objects:
    if o.type == "MESH":
        o.data.materials.clear()
        o.data.materials.append(m)
world.color = (0, 0, 0)
scene.view_settings.view_transform = "Raw"
scene.render.filepath = f"{OUT}/depth.png"
bpy.ops.render.render(write_still=True)
print("ok:blockout-pots", OUT, W, H)
