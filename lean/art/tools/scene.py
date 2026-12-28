"""Shared scene parts for the lean art block-outs: greenhouse, bench, props, camera and the two passes.

A scene script does:

    import scene, figures
    scene.reset()
    scene.greenhouse()                      # floor, wall, posts, beam, hanging globes, floor plants
    scene.bench(top=0.75)                   # a darker wooden workbench
    ... props and figures ...
    scene.check_inside(points)              # every counted object inside the middle 60 % of the width
    scene.render(OUT, cam_loc, cam_target)  # OUT/clay.png and OUT/depth.png, 1600x1000, lossless

Colours follow the macron.dev palette: dark soil, a bench darker than floor and wall, so shapes separate.
"""
import math
import os
import sys

import bpy
from bpy_extras.object_utils import world_to_camera_view
from mathutils import Euler, Vector

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import need_gpu  # noqa: E402,F401  (stops here on a computer without a graphics card)

WOOD, WOOD_D, POT, POT_RIM, SOIL = (0.36, 0.22, 0.12), (0.26, 0.15, 0.08), (0.78, 0.42, 0.26), (0.86, 0.52, 0.34), (0.16, 0.1, 0.06)
LEAF, GLASS, WALL, FLOOR, BEAM = (0.35, 0.55, 0.3), (0.8, 0.9, 0.92), (0.88, 0.93, 0.88), (0.9, 0.84, 0.72), (0.6, 0.42, 0.25)
W, H = 1600, 1000
_mats = {}


def reset():
    bpy.ops.wm.read_factory_settings(use_empty=True)
    _mats.clear()
    import figures
    figures._mats.clear()


def mat(rgb):
    if rgb not in _mats:
        m = bpy.data.materials.new(f"sc{len(_mats)}")
        m.diffuse_color = (*rgb, 1.0)
        _mats[rgb] = m
    return _mats[rgb]


def _finish(o, name, color, smooth=True):
    o.name = name
    o.data.materials.append(mat(color))
    if smooth:
        for p in o.data.polygons:
            p.use_smooth = True
    return o


def box(name, loc, size, color, rot=(0, 0, 0), bevel=0.02):
    bpy.ops.mesh.primitive_cube_add(size=2, location=loc, rotation=Euler([math.radians(a) for a in rot]))
    o = bpy.context.active_object
    o.scale = tuple(s / 2 for s in size)
    bpy.ops.object.transform_apply(location=False, rotation=False, scale=True)
    if bevel:
        b = o.modifiers.new("bevel", "BEVEL")
        b.width, b.segments = bevel, 3
    return _finish(o, name, color, smooth=False)


def sphere(name, loc, radii, color):
    bpy.ops.mesh.primitive_uv_sphere_add(segments=32, ring_count=16, radius=1, location=loc)
    o = bpy.context.active_object
    o.scale = radii
    return _finish(o, name, color)


def cyl(name, loc, r, depth, color, verts=48):
    bpy.ops.mesh.primitive_cylinder_add(vertices=verts, radius=r, depth=depth, location=loc)
    return _finish(bpy.context.active_object, name, color)


def capsule(name, p0, p1, r, color):
    p0, p1 = Vector(p0), Vector(p1)
    d = p1 - p0
    bpy.ops.mesh.primitive_cylinder_add(vertices=24, radius=r, depth=d.length, location=(p0 + p1) / 2)
    o = _finish(bpy.context.active_object, name, color)
    o.rotation_euler = d.to_track_quat("Z", "Y").to_euler()
    return o


def pot(name, x, y, z, R, h):
    """A terracotta pot: tapered body, rim band, dark soil."""
    bpy.ops.mesh.primitive_cone_add(vertices=64, radius1=0.72 * R, radius2=0.94 * R, depth=h, location=(x, y, z + h / 2))
    _finish(bpy.context.active_object, name, POT)
    cyl(name + "-rim", (x, y, z + h - 0.06 * h), R, 0.14 * h, POT_RIM)
    cyl(name + "-soil", (x, y, z + h - 0.04 * h), 0.84 * R, 0.14 * h, SOIL)


def greenhouse(depth_y=3.0):
    box("floor", (0, 1.5, -0.01), (16, 12, 0.02), FLOOR, bevel=0)
    box("wall", (0, depth_y + 0.8, 1.8), (16, 0.05, 3.6), WALL, bevel=0)
    for x in (-2.8, 0.0, 2.8):
        box(f"post{x}", (x, depth_y, 1.8), (0.16, 0.16, 3.6), BEAM)
    box("beam", (0, depth_y, 3.55), (6.0, 0.18, 0.18), BEAM)
    for x, z in ((-2.0, 2.75), (-0.8, 3.0), (2.0, 2.85)):
        capsule(f"rope{x}", (x, depth_y - 0.6, 3.55), (x, depth_y - 0.6, z + 0.2), 0.006, WOOD_D)
        sphere(f"globe{x}", (x, depth_y - 0.6, z), (0.2,) * 3, GLASS)
        sphere(f"tilla{x}", (x, depth_y - 0.6, z - 0.06), (0.11, 0.11, 0.07), LEAF)
    for x in (-2.5, 2.6):
        cyl(f"floorpot{x}", (x, 1.4, 0.22), 0.28, 0.44, POT)
        sphere(f"plant{x}", (x, 1.4, 0.75), (0.4, 0.4, 0.45), LEAF)


def bench(top=0.75, size=(2.4, 1.2), y=0.0):
    sx, sy = size
    box("bench-top", (0, y, top - 0.04), (sx, sy, 0.08), WOOD)
    for dx in (-sx / 2 + 0.1, sx / 2 - 0.1):
        for dy in (-sy / 2 + 0.1, sy / 2 - 0.1):
            box(f"leg{dx}{dy}", (dx, y + dy, (top - 0.08) / 2), (0.1, 0.1, top - 0.08), WOOD_D)
    return top


_cam = None


def camera(loc, target, lens=32):
    global _cam
    scene = bpy.context.scene
    if _cam is None:
        _cam = bpy.data.objects.new("cam", bpy.data.cameras.new("cam"))
        scene.collection.objects.link(_cam)
    scene.camera = _cam
    _cam.location = loc
    _cam.rotation_euler = (Vector(target) - Vector(loc)).to_track_quat("-Z", "Y").to_euler()
    _cam.data.lens = lens
    scene.render.resolution_x, scene.render.resolution_y = W, H
    bpy.context.view_layer.update()
    return _cam


def check_inside(points, lo=0.2, hi=0.8, what="counted objects"):
    """Assert every point projects inside the middle 60 % of the frame's width (and inside the frame)."""
    scene = bpy.context.scene
    for p in points:
        v = world_to_camera_view(scene, scene.camera, Vector(p))
        assert lo <= v.x <= hi and 0.0 <= v.y <= 1.0 and v.z > 0, f"{what}: {tuple(round(c, 2) for c in p)} projects to x={v.x:.2f} y={v.y:.2f}"


def render(out, near, far):
    """clay.png (material colours, soft studio light, shadows, cavity) and depth.png (white near, black far)."""
    os.makedirs(out, exist_ok=True)
    scene = bpy.context.scene
    scene.world = scene.world or bpy.data.worlds.new("world")
    scene.render.image_settings.file_format = "PNG"
    scene.render.image_settings.color_depth = "8"
    scene.render.image_settings.compression = 15
    scene.render.dither_intensity = 0.0
    scene.render.engine = "BLENDER_WORKBENCH"
    scene.view_settings.view_transform = "Standard"
    sh = scene.display.shading
    sh.type, sh.light, sh.color_type = "SOLID", "STUDIO", "MATERIAL"
    sh.show_shadows = sh.show_cavity = True
    sh.shadow_intensity = 0.35
    sh.background_type, sh.background_color = "VIEWPORT", WALL
    scene.render.filepath = f"{out}/clay.png"
    bpy.ops.render.render(write_still=True)

    scene.render.engine = "BLENDER_EEVEE"
    m = bpy.data.materials.new("depth")
    m.use_nodes = True
    nt = m.node_tree
    nt.nodes.clear()
    cd, mr = nt.nodes.new("ShaderNodeCameraData"), nt.nodes.new("ShaderNodeMapRange")
    mr.inputs["From Min"].default_value, mr.inputs["From Max"].default_value = near, far
    mr.inputs["To Min"].default_value, mr.inputs["To Max"].default_value = 1.0, 0.0
    em, o = nt.nodes.new("ShaderNodeEmission"), nt.nodes.new("ShaderNodeOutputMaterial")
    nt.links.new(cd.outputs["View Z Depth"], mr.inputs["Value"])
    nt.links.new(mr.outputs["Result"], em.inputs["Color"])
    nt.links.new(em.outputs["Emission"], o.inputs["Surface"])
    for ob in scene.objects:
        if ob.type == "MESH":
            ob.data.materials.clear()
            ob.data.materials.append(m)
    scene.world.color = (0, 0, 0)
    scene.view_settings.view_transform = "Raw"
    scene.render.filepath = f"{out}/depth.png"
    bpy.ops.render.render(write_still=True)
