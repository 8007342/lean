"""What the films have in common: keys frame by frame, jumps, heads that follow a piece, blinks, and rendering a part of the frames.

A film program makes its scene, writes keys with this module, checks the counts on every frame from the scene itself, and calls `film.run`.
    ... OUT_DIR --check                     only the checks on every frame
    ... OUT_DIR --proof                     a small picture of every second frame, to judge the timing (a playblast)
    ... OUT_DIR --frames 0 199              the final pictures OUT_DIR/f0000.png ...; several programs can share the work
24 pictures a second. The camera does not move. Only one thing happens at a time.
"""
import json
import math
import os
import sys

import bpy
from mathutils import Vector

import blockout_classics as C
import scene as S

FPS = 24


def key(o, path, frame, value, index=-1):
    """One key with straight lines between keys: the curve itself is computed, so nothing is left to an interpolation."""
    if index < 0:
        setattr(o, path, value)
    else:
        getattr(o, path)[index] = value
    o.keyframe_insert(path, index=index, frame=frame)


def finish_keys():
    for o in bpy.data.objects:
        for c in curves(o):
            for k in c.keyframe_points:
                k.interpolation = "LINEAR"


def curves(o):
    a = o.animation_data and o.animation_data.action
    if not a:
        return []
    if hasattr(a, "fcurves"):
        return list(a.fcurves)
    return [c for layer in a.layers for strip in layer.strips for bag in strip.channelbags for c in bag.fcurves]


def ease(t):
    return t * t * (3 - 2 * t)


def squash(o, frame, z):
    """The volume stays the same."""
    key(o, "scale", frame, (1 / math.sqrt(z), 1 / math.sqrt(z), z))


def jump(o, a, b, start, frames, height):
    """An arc from a to b: even steps to the side, and a parabola in height."""
    a, b = Vector(a), Vector(b)
    for i in range(frames + 1):
        t = i / frames
        key(o, "location", start + i, a.lerp(b, t) + Vector((0, 0, 4 * height * t * (1 - t))))


def turn(o, index, start, frames, to):
    """Turns a joint softly from where it is to the angle `to` (degrees)."""
    a, b = o.rotation_euler[index], math.radians(to)
    for i in range(frames + 1):
        key(o, "rotation_euler", start + i, a + (b - a) * ease(i / frames), index)


def hang(names, joint):
    """Things that were put into a hand in world axes now hang on it, so they go where the hand goes."""
    j = bpy.data.objects[joint]
    bpy.context.view_layer.update()
    for n in names:
        o = bpy.data.objects[n]
        o.parent, o.matrix_parent_inverse = j, j.matrix_world.inverted()


def yaw_to(joint, point):
    """How far (degrees) a head has to turn from its rest so that it looks at a point; at most 24 to each side."""
    bpy.context.view_layer.update()
    p = joint.matrix_world.inverted() @ Vector(point)
    now = math.degrees(joint.rotation_euler.z)
    return max(-24, min(24, now + math.degrees(math.atan2(p.x, -p.y))))


def blink(names, frame):
    """Two frames to close, one closed, three to open."""
    for n in names:
        o = bpy.data.objects[n]
        full = o.scale.copy()
        for f, s in ((0, 1), (2, 0.08), (3, 0.08), (6, 1)):
            key(o, "scale", frame + f, (full.x, full.y, full.z * s))
        o.scale = full


def parts(prefix):
    """Joins the parts with one colour that hang on the same joint. The joints stay, so the figure can move."""
    groups = {}
    for o in bpy.data.objects:
        if o.name.startswith(prefix + "-") and o.type == "MESH" and "-eye" not in o.name and "-glint" not in o.name and o.data.materials:
            groups.setdefault((o.parent.name if o.parent else "", o.data.materials[0].name), []).append(o)
    for objs in groups.values():
        if len(objs) > 1:
            bpy.ops.object.select_all(action="DESELECT")
            for o in objs:
                o.select_set(True)
            bpy.context.view_layer.objects.active = objs[0]
            bpy.ops.object.convert(target="MESH")
            bpy.ops.object.join()


def run(name, build, cam, light, size=(1280, 800)):
    """build() returns (number of frames, check(frame) -> None or a text that says what is wrong, notes for film.json)."""
    os.makedirs(C.OUT, exist_ok=True)
    S.W, S.H = size
    last, check, notes = build()
    finish_keys()
    sc = bpy.context.scene
    sc.display.light_direction = Vector(light).normalized()
    sc.frame_start, sc.frame_end = 0, last - 1
    sc.render.fps = FPS
    sc.frame_set(0)
    C.seamless = parts                                      # a still joins the whole figure; a film must keep the joints
    C.shot(name, *cam)
    wrong = []
    for f in range(last):
        sc.frame_set(f)
        w = check(f)
        if w:
            wrong.append((f, w))
    assert not wrong, wrong[:5]
    print(f"ok:film-checked {name}: {last} frames, {last / FPS:.1f} s")
    with open(os.path.join(C.OUT, "film.json"), "w") as h:
        json.dump({"name": name, "frames": last, "fps": FPS, "seconds": round(last / FPS, 2), "size_px": size, **notes}, h, indent=1)
    todo, form = range(0), "f%04d.png"
    if "--proof" in sys.argv:
        sc.render.resolution_percentage, todo, form = 50, range(0, last, 2), "p%04d.png"
        if "--of" in sys.argv:
            i = sys.argv.index("--of")
            todo = range(2 * int(sys.argv[i + 1]), last, 2 * int(sys.argv[i + 2]))
    elif "--frames" in sys.argv:
        i = sys.argv.index("--frames")
        todo = range(int(sys.argv[i + 1]), min(last, int(sys.argv[i + 2]) + 1))
    for f in todo:
        sc.frame_set(f)
        sc.render.filepath = os.path.join(C.OUT, form % f)
        bpy.ops.render.render(write_still=True)
    print("ok:film-rendered", name, len(todo))
