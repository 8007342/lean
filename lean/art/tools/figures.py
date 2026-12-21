"""Reusable Blender figures of Tlatoāni and Mācron, built to the macron.dev canon. WORKING MODELS, NOT CANON:
the operator has not approved them (proportions taken from macron.dev "Quote Anchors Hold", "Ranitas Quiet Pond"
and "Understand Movement"; see lean/art/tools/README.md).

Import from a scene script run with the bpy wheel (Python 3.13):

    import sys; sys.path.insert(0, "lean/art/tools")
    import figures
    tla = figures.tlatoani(loc=(x, y, z), height=1.25, facing=-90, pose={"arm_r": "reach"})
    mac = figures.macron(loc=(x, y, z), height=0.32, facing=-90, pose={"arms": "lift"})

Each figure is a hierarchy under one empty (its root), so a scene can move,
turn or animate it as a whole, and every joint is its own empty: pose a figure by
rotating its joints (named "<prefix>-<joint>"), keyframe them for animation.
Units are metres; `height` scales the whole figure from its canon proportions.

Canon checklist (sections 3-8 and 15-22 of the canon), built in:
- Tlatoāni: clearly an axolotl, pink, three feathery gill stalks a side, exactly one
  tail, smooth rounded proportions, big dark eyes, no mustache, no ears, no crown;
  cream tunic with teal geometric trim at hem, sleeves and collar.
- Mācron: toy-sized, compact rounded cream shell, dark screen face with two cyan
  eyes, one antenna with a cyan orb, exactly two arms (the right one modular,
  with a ring at its shoulder), two short legs; clearly robotic, never an animal.
The proxies are made for depth and outline control of image and video models:
their silhouettes, not their textures, are what the models follow.
"""
import math

import bpy
from mathutils import Euler, Vector

PINK = (0.953, 0.604, 0.604)
PINK_D = (0.89, 0.5, 0.52)
CORAL = (0.925, 0.435, 0.482)
CREAM = (0.937, 0.878, 0.769)
TEAL = (0.153, 0.427, 0.412)
EYE = (0.03, 0.03, 0.04)
SHELL = (0.894, 0.831, 0.71)
SCREEN = (0.04, 0.05, 0.07)
CYAN = (0.25, 0.95, 0.9)
JOINT = (0.75, 0.7, 0.62)

_mats = {}


def mat(rgb, rough=0.6, emit=0.0):
    key = (rgb, rough, emit)
    if key not in _mats:
        m = bpy.data.materials.new(f"fig{len(_mats)}")
        m.diffuse_color = (*rgb, 1.0)
        m.use_nodes = True
        b = m.node_tree.nodes.get("Principled BSDF")
        if b:
            b.inputs["Base Color"].default_value = (*rgb, 1.0)
            b.inputs["Roughness"].default_value = rough
            if emit:
                b.inputs["Emission Color"].default_value = (*rgb, 1.0)
                b.inputs["Emission Strength"].default_value = emit
        _mats[key] = m
    return _mats[key]


def _link(o):
    bpy.context.scene.collection.objects.link(o)
    return o


def empty(name, loc=(0, 0, 0), parent=None, rot=(0, 0, 0)):
    e = _link(bpy.data.objects.new(name, None))
    e.empty_display_size = 0.02
    e.parent = parent
    e.location = loc
    e.rotation_euler = Euler([math.radians(a) for a in rot])
    return e


def _mesh(op, name, parent, loc, scale, color, rot=(0, 0, 0), subsurf=0, **kw):
    op(**kw)
    o = bpy.context.active_object
    o.name = name
    o.data.materials.append(color if isinstance(color, bpy.types.Material) else mat(color))
    for p in o.data.polygons:
        p.use_smooth = True
    if subsurf:
        m = o.modifiers.new("smooth", "SUBSURF")
        m.levels = m.render_levels = subsurf
    o.parent = parent
    o.location, o.scale = loc, scale
    o.rotation_euler = Euler([math.radians(a) for a in rot])
    return o


def blob(name, parent, loc, radii, color, rot=(0, 0, 0)):
    """A smooth ellipsoid (a subdivided cube reads rounder in outlines than a UV sphere)."""
    return _mesh(bpy.ops.mesh.primitive_uv_sphere_add, name, parent, loc, radii, color, rot,
                 segments=40, ring_count=20, radius=1)


def rod(name, parent, p0, p1, r0, r1, color, caps=True):
    """A tapered capsule from p0 to p1 (radii r0 -> r1), in the parent's space."""
    p0, p1 = Vector(p0), Vector(p1)
    d = p1 - p0
    bpy.ops.mesh.primitive_cone_add(vertices=32, radius1=r0, radius2=r1, depth=d.length)
    o = bpy.context.active_object
    o.name = name
    o.data.materials.append(mat(color))
    for p in o.data.polygons:
        p.use_smooth = True
    o.parent = parent
    o.location = (p0 + p1) / 2
    o.rotation_euler = d.to_track_quat("Z", "Y").to_euler()
    if caps:
        blob(name + "-a", parent, p0, (r0,) * 3, color)
        blob(name + "-b", parent, p1, (r1,) * 3, color)
    return o


def rbox(name, parent, loc, half, radius, color):
    """A rounded box: half-extents `half`, edges rounded with `radius` (real units, scale applied)."""
    bpy.ops.mesh.primitive_cube_add(size=2)
    o = bpy.context.active_object
    o.name = name
    o.scale = half
    bpy.ops.object.transform_apply(location=False, rotation=False, scale=True)
    b = o.modifiers.new("round", "BEVEL")
    b.width, b.segments, b.limit_method = radius, 8, "NONE"
    o.data.materials.append(mat(color))
    for p in o.data.polygons:
        p.use_smooth = True
    o.parent = parent
    o.location = loc
    return o


def ring(name, parent, loc, r, thick, color, rot=(0, 0, 0)):
    return _mesh(bpy.ops.mesh.primitive_torus_add, name, parent, loc, (1, 1, 1), color, rot,
                 major_radius=r, minor_radius=thick, major_segments=48, minor_segments=12)


# ------------------------------------------------------------------ Tlatoāni
def tlatoani(prefix="tla", loc=(0, 0, 0), height=1.2, facing=0.0, pose=None):
    """Tlatoāni standing, feet at `loc`, facing `facing` degrees about Z (0 = towards -Y).

    pose keys (all optional):
      arm_r / arm_l: "rest" | "reach" | "point" | "up"   (his right is the viewer's left when he faces the camera)
      head_tilt: degrees (positive: tilts to his left), head_turn: degrees
      gills: spread factor 0.7 .. 1.3
      tail: swing degrees
    Returns the root empty; joints: <prefix>-root, -body, -neck, -head, -arm_r, -arm_l, -tail0..3, -gill<side><k>.
    """
    pose = pose or {}
    s = height / 1.2                                         # canon proportions at 1.2 m
    root = empty(f"{prefix}-root", loc, rot=(0, 0, facing))
    root.scale = (s, s, s)
    body = empty(f"{prefix}-body", (0, 0, 0), root)

    # legs: short, rounded, pink, four-toed feet read as a soft paddle
    for side in (-1, 1):
        leg = empty(f"{prefix}-leg_{'l' if side > 0 else 'r'}", (side * 0.13, 0, 0.22), body)
        rod(f"{prefix}-thigh{side}", leg, (0, 0, 0), (0, -0.02, -0.16), 0.075, 0.065, PINK)
        blob(f"{prefix}-foot{side}", leg, (0, -0.06, -0.2), (0.09, 0.12, 0.04), PINK)
        for t in range(4):
            a = math.radians(-30 + 20 * t)
            blob(f"{prefix}-toe{side}{t}", leg, (0.07 * math.sin(a), -0.06 - 0.12 * math.cos(a), -0.2), (0.025, 0.03, 0.022), PINK)

    # tunic: a soft bell from shoulders to knees, teal key-pattern band at the hem, open collar
    blob(f"{prefix}-tunic", body, (0, 0, 0.45), (0.25, 0.2, 0.27), CREAM)
    ring(f"{prefix}-hem", body, (0, 0, 0.21), 0.2, 0.028, TEAL)
    for k in range(16):                                      # the step-fret marks of the hem band
        a = 2 * math.pi * k / 16
        blob(f"{prefix}-fret{k}", body, (0.215 * math.cos(a), 0.175 * math.sin(a), 0.255), (0.025, 0.025, 0.018), TEAL)
    blob(f"{prefix}-belly", body, (0, -0.07, 0.43), (0.2, 0.14, 0.22), CREAM)
    ring(f"{prefix}-collar", body, (0, -0.02, 0.7), 0.11, 0.025, TEAL, rot=(15, 0, 0))

    # head: wide, soft, slightly flattened; big dark eyes; small smile; blush; no ears
    neck = empty(f"{prefix}-neck", (0, 0, 0.72), body)
    head = empty(f"{prefix}-head", (0, 0, 0.22), neck, rot=(0, pose.get("head_tilt", 0), pose.get("head_turn", 0)))
    blob(f"{prefix}-skull", head, (0, 0, 0), (0.4, 0.31, 0.28), PINK)
    blob(f"{prefix}-cheek-mass", head, (0, -0.06, -0.08), (0.36, 0.26, 0.17), PINK)
    for side in (-1, 1):
        blob(f"{prefix}-eye{side}", head, (side * 0.15, -0.29, 0.02), (0.045, 0.02, 0.055), EYE)
        blob(f"{prefix}-glint{side}", head, (side * 0.15 + 0.013, -0.308, 0.042), (0.012, 0.005, 0.012), (1, 1, 1))
        blob(f"{prefix}-blush{side}", head, (side * 0.24, -0.23, -0.06), (0.045, 0.012, 0.025), CORAL)
    rod(f"{prefix}-smile", head, (-0.05, -0.3, -0.08), (0.05, -0.3, -0.08), 0.006, 0.006, PINK_D)

    # gills: three feathery stalks a side, each a curved stalk with fronds along its upper edge
    spread = pose.get("gills", 1.0)
    for side in (-1, 1):
        for k, (ang, ln) in enumerate(((42, 0.25), (8, 0.28), (-26, 0.23))):
            g = empty(f"{prefix}-gill{side}{k}", (side * 0.33, 0.02, 0.1 - 0.08 * k), head,
                      rot=(0, -side * ang * spread, 0))
            pts = [(side * ln * t, 0, 0.04 * math.sin(math.pi * t)) for t in (0, 0.33, 0.66, 1.0)]
            for i in range(3):
                rod(f"{prefix}-gill{side}{k}s{i}", g, pts[i], pts[i + 1], 0.03 - 0.006 * i, 0.024 - 0.006 * i, CORAL, caps=i == 2)
            for f in range(6):                               # fronds
                t = 0.2 + 0.14 * f
                x = side * ln * t
                rod(f"{prefix}-gill{side}{k}f{f}", g, (x, 0, 0.02), (x + side * 0.03, 0, 0.075), 0.011, 0.006, CORAL, caps=False)

    # arms: from the shoulders, sleeve with teal cuff, a soft four-fingered hand
    arm_rot = {"rest": (0, 0, 0), "reach": (-70, 0, 15), "point": (-85, 0, 5), "up": (-150, 0, 10)}
    for side, key in ((-1, "arm_r"), (1, "arm_l")):
        rx, ry, rz = arm_rot[pose.get(key, "rest")]
        sh = empty(f"{prefix}-{key}", (side * 0.22, -0.02, 0.63), body, rot=(rx, side * -12 + ry, side * rz))
        blob(f"{prefix}-sleeve{side}", sh, (side * 0.02, 0, -0.05), (0.085, 0.085, 0.09), CREAM)
        ring(f"{prefix}-cuff{side}", sh, (side * 0.03, 0, -0.12), 0.06, 0.016, TEAL)
        rod(f"{prefix}-forearm{side}", sh, (side * 0.03, 0, -0.1), (side * 0.05, 0, -0.3), 0.055, 0.048, PINK)
        hand = empty(f"{prefix}-hand{side}", (side * 0.05, 0, -0.33), sh)
        blob(f"{prefix}-palm{side}", hand, (0, 0, 0), (0.05, 0.035, 0.045), PINK)
        for f in range(4):
            a = math.radians(-35 + 23 * f)
            rod(f"{prefix}-finger{side}{f}", hand, (0.03 * math.sin(a), -0.01, -0.03), (0.06 * math.sin(a), -0.02, -0.08), 0.013, 0.011, PINK)

    # tail: exactly one, long, flattened, tapering; a translucent coral fin along its top
    # Each segment hangs on its own joint at its start, so a scene can curl the tail joint by joint.
    swing = pose.get("tail", 0)
    seg = [(0.0, 0.18, -0.08), (0.06, 0.16, -0.02), (0.08, 0.14, 0.06)]   # each segment, relative to its joint
    radii = [(0.1, 0.075), (0.075, 0.045), (0.045, 0.015)]
    joint = empty(f"{prefix}-tail0", (0, 0.2, 0.3), body, rot=(0, 0, swing))
    for i, (d, (r0, r1)) in enumerate(zip(seg, radii)):
        if i:
            joint = empty(f"{prefix}-tail{i}", seg[i - 1], joint, rot=(0, 0, swing * 0.5))
        rod(f"{prefix}-tailseg{i}", joint, (0, 0, 0), d, r0, r1, PINK)
        blob(f"{prefix}-fin{i}", joint, Vector(d) * 0.5 + Vector((0, 0, r0 * 0.9)), (0.015, 0.09, 0.045), CORAL)
    return root


# ------------------------------------------------------------------ Mācron
def macron(prefix="mac", loc=(0, 0, 0), height=0.32, facing=0.0, pose=None, mood="curious"):
    """Mācron standing, feet at `loc`, facing `facing` degrees about Z (0 = towards -Y).

    pose keys (all optional):
      arms: "rest" | "lift" (both up, holding something above the head) | "wave" | "offer" (forward)
      head_tilt: degrees, head_turn: degrees
    mood: "curious" | "happy" | "puzzled" | "proud" — shapes the two cyan eyes on the screen.
    Returns the root empty; joints: <prefix>-root, -body, -head, -arm_r, -arm_l, -hand_r, -hand_l, -antenna.
    `<prefix>-hand_r` / `-hand_l` are where a scene parents a held prop.
    """
    pose = pose or {}
    s = height / 0.32                                        # canon proportions at 32 cm (toy-sized)
    root = empty(f"{prefix}-root", loc, rot=(0, 0, facing))
    root.scale = (s, s, s)
    body = empty(f"{prefix}-body", (0, 0, 0), root)

    for side in (-1, 1):                                     # two short legs with rounded feet
        rod(f"{prefix}-leg{side}", body, (side * 0.035, 0, 0.07), (side * 0.035, 0, 0.025), 0.022, 0.022, SHELL, caps=False)
        blob(f"{prefix}-foot{side}", body, (side * 0.037, -0.008, 0.015), (0.03, 0.04, 0.017), SHELL)
    rbox(f"{prefix}-torso", body, (0, 0, 0.1), (0.055, 0.045, 0.045), 0.025, SHELL)
    blob(f"{prefix}-chest", body, (0, -0.05, 0.115), (0.018, 0.006, 0.018), CYAN)

    head = empty(f"{prefix}-head", (0, 0, 0.15), body, rot=(pose.get("head_tilt", 0), 0, pose.get("head_turn", 0)))
    rbox(f"{prefix}-shell", head, (0, 0, 0.07), (0.09, 0.072, 0.075), 0.04, SHELL)
    rbox(f"{prefix}-screen", head, (0, -0.07, 0.07), (0.07, 0.006, 0.055), 0.025, SCREEN)
    eye_mat = mat(CYAN, emit=2.0)
    shape = {"curious": (1.0, 1.0), "happy": (1.0, 0.5), "puzzled": (1.15, 0.8), "proud": (0.9, 0.55)}[mood]
    for side in (-1, 1):
        sy = shape[0] if side < 0 else shape[1] if mood == "puzzled" else shape[0]
        blob(f"{prefix}-eye{side}", head, (side * 0.028, -0.079, 0.07), (0.011, 0.004, 0.018 * sy * (shape[1] if mood != "puzzled" else 1)), eye_mat)
        _mesh(bpy.ops.mesh.primitive_cylinder_add, f"{prefix}-ear{side}", head, (side * 0.093, 0, 0.065), (0.022, 0.022, 0.008), TEAL,
              rot=(0, 90, 0), vertices=32, radius=1, depth=2)
    ant = empty(f"{prefix}-antenna", (0, 0, 0.135), head)
    rod(f"{prefix}-stalk", ant, (0, 0, 0), (0, 0, 0.05), 0.004, 0.003, SHELL, caps=False)
    blob(f"{prefix}-orb", ant, (0, 0, 0.058), (0.012,) * 3, eye_mat)

    arm_rot = {"rest": (0, 0, 0), "lift": (-165, 0, 0), "wave": (-150, 0, 25), "offer": (-80, 0, 0)}
    for side, key in ((-1, "arm_r"), (1, "arm_l")):
        rx, ry, rz = arm_rot[pose.get(key, pose.get("arms", "rest"))]
        sh = empty(f"{prefix}-{key}", (side * 0.062, 0, 0.13), body, rot=(rx, ry, side * rz))
        if side < 0:                                         # the modular right arm: a ring at the shoulder
            ring(f"{prefix}-module", sh, (0, 0, -0.006), 0.016, 0.005, TEAL, rot=(0, 90, 0))
        rod(f"{prefix}-upper{side}", sh, (0, 0, 0), (side * 0.005, 0, -0.05), 0.013, 0.012, SHELL)
        blob(f"{prefix}-elbow{side}", sh, (side * 0.005, 0, -0.05), (0.013,) * 3, JOINT)
        rod(f"{prefix}-lower{side}", sh, (side * 0.005, 0, -0.05), (side * 0.008, 0, -0.095), 0.012, 0.011, SHELL)
        hand = empty(f"{prefix}-hand_{key[-1]}", (side * 0.008, 0, -0.105), sh)
        blob(f"{prefix}-mitt{side}", hand, (0, 0, 0), (0.016, 0.014, 0.016), SHELL)
    return root
