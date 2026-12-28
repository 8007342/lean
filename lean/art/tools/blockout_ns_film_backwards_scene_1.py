"""Block-out for scene 1 of `ns-film-backwards`: two film strips. The lower one is the upper one in the opposite order, each wave upside down.

    blender-python lean/art/tools/blockout_ns_film_backwards_scene_1.py OUT_DIR

The curve in each picture is the velocity over the place; the thin straight line is the velocity 0. It has a sharp crest and a flat trough,
so that nobody can take the turned wave for the same wave moved along. Asserted: opposite order, and each wave turned about the line.
"""
import json
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bpy  # noqa: E402
from mathutils import Vector  # noqa: E402
import blockout_classics as C  # noqa: E402
import blockout_ns_film_backwards as H  # noqa: E402  (the hero: its room, colours and film)
import courtyard as yard  # noqa: E402
import exact  # noqa: E402
import scene as S  # noqa: E402

NAME = "ns-film-backwards-scene-1"
FW, FH, GAP, STEP = 0.43, 0.27, 0.035, 50                    # one picture; the gap; degrees between two pictures
MID, TILT = Vector((0.32, -0.02, 0.86)), 52                  # middle and slope of the board
RIGHT, UP = Vector((1, 0, 0)), Vector((0, math.cos(math.radians(TILT)), math.sin(math.radians(TILT))))
OUT_ = RIGHT.cross(UP)                                       # out of the board, towards the viewer


def velocity(u, phase):
    a = 2 * math.pi * 1.25 * u + math.radians(phase)
    return 0.2 * math.sin(a) + 0.085 * math.sin(2 * a - math.pi / 2)


def strip(tag, y, pictures):
    """pictures: (phase, sign) from left to right."""
    c = MID + UP * y
    ln = 3 * FW + 4 * GAP
    rot = (TILT, 0, 0)
    names = [f"strip-{tag}"]
    S.box(names[0], c + OUT_ * 0.012, (ln, FH + 0.115, 0.008), H.FILM, rot=rot, bevel=0)
    n = 23
    for k in range(n):
        for s in (-1, 1):
            S.box(f"hole-{tag}{k}{s}", c + RIGHT * (ln * ((k + 0.5) / n - 0.5)) + UP * (s * (FH / 2 + 0.03)) + OUT_ * 0.014, (0.03, 0.022, 0.008), H.CREAM, rot=rot, bevel=0)
            names.append(f"hole-{tag}{k}{s}")
    for k, (phase, sign) in enumerate(pictures):
        at = c + RIGHT * ((k - 1) * (FW + GAP)) + OUT_ * 0.0145
        S.box(f"frame-{tag}{k}", at, (FW, FH, 0.008), H.CREAM, rot=rot, bevel=0)
        H.profile = lambda u, p, g=sign: 0.5 + g * velocity(u, p)
        names += [f"frame-{tag}{k}"] + H.wave(f"wave-{tag}{k}", at + OUT_ * 0.0055, RIGHT, UP, FW, FH, phase, OUT_ * 0.001)
        S.capsule(f"zero-{tag}{k}", at + OUT_ * 0.0085 - RIGHT * (FW / 2 - 0.004), at + OUT_ * 0.0085 + RIGHT * (FW / 2 - 0.004), 0.0018, H.FILM)
        names.append(f"zero-{tag}{k}")
    return names


def build():
    C.start(False)
    H.room()
    for o in list(bpy.data.objects):                         # no screen and no lantern here
        if o.name.startswith("wall-"):
            bpy.data.objects.remove(o, do_unlink=True)
    S.box("table", (0.12, 0.08, H.TABLE - 0.03), (3.2, 0.85, 0.06), H.OAK, bevel=0.012)
    for x in (-1.35, 1.6):
        for y in (-0.26, 0.42):
            S.box(f"table-leg{x}{y}", (x, y, (H.TABLE - 0.06) / 2), (0.08, 0.08, H.TABLE - 0.06), H.OAK_D)
    S.box("board", MID - OUT_ * 0.012, (1.62, 0.92, 0.03), H.FRAME, rot=(TILT, 0, 0), bevel=0.008)
    S.box("board-foot", (MID.x, -0.33, H.TABLE + 0.02), (1.62, 0.05, 0.04), H.OAK_D, bevel=0.006)
    first = [(k * STEP, 1) for k in range(3)]
    second = [(p, -s) for p, s in reversed(first)]
    over = strip("a", 0.2, first) + strip("b", -0.205, second)
    us = [i / 100 for i in range(101)]
    alike = min(max(abs(velocity(u, 0) + velocity(u, p)) for u in us) for p in range(360))
    assert alike > 0.08, "the wave upside down is no moved copy of the wave"
    assert [p for p, _ in second] == [p for p, _ in first][::-1] and all(a[1] == -b[1] for a, b in zip(first, second)), "opposite order, each turned"
    S.box("step", (-1.25, 0.74, 0.125), (0.7, 0.45, 0.25), H.OAK_D, bevel=0.01)
    C.tla((-1.25, 0.72, 0.25), 1.05, facing=20, aim_r=(20, 10, 0), aim_l=(20, 10, 0), tail=50, head_turn=4)
    yard.tail_out(-1, lift=(24, 8, 24))
    body = bpy.data.objects["tla-body"]
    bpy.ops.mesh.primitive_cone_add(vertices=48, radius1=0.285, radius2=0.14, depth=0.56)
    o = S._finish(bpy.context.active_object, "tla-coat", H.COAT)
    o.parent, o.location, o.scale = body, (0, 0.0, 0.46), (1, 0.87, 1)
    C.mac((1.42, -0.06, H.TABLE), 0.5, facing=-42, aim_r=(62, -4, 0), aim_l=(20, 16, 0), mood="curious")
    for o in bpy.data.objects:
        if o.name.startswith(("strip", "hole", "frame", "wave", "zero", "can", "shelf")):
            o.display.show_shadows = False
    return over


if __name__ == "__main__":
    S.W, S.H = 1200, 750
    os.makedirs(C.OUT, exist_ok=True)
    over = build()
    C.SKY = H.DARK_D
    bpy.context.scene.display.light_direction = Vector((0.2, 0.15, 0.97)).normalized()
    C.shot(NAME, (0.03, -2.95, 1.75), (0.03, 0.1, 0.92), 33.5)
    things = [f"wave-{t}{k}" for t in "ab" for k in range(3)]
    seen = {k: v["part_seen"] for k, v in exact.layers(C.OUT, NAME, things, over, bare=over).items()}
    print(seen)
    assert min(seen.values()) > 0.93
    gap = exact.apart(C.OUT, NAME)
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump({"strips": 2, "picturesOnEach": 3, "stepDegrees": STEP, "second": "opposite order, each wave turned upside down", "partSeen": seen, "gapToTheFriends_px": gap, "size_px": [S.W, S.H]}, f, indent=1)
    print("ok:blockout", NAME)
