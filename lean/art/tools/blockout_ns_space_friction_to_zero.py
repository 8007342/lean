"""Block-out for the hero of `ns-space-friction-to-zero`: three deep jars, three ribbons of dye, and a small sandglass that still runs.

    blender-python lean/art/tools/blockout_ns_space_friction_to_zero.py OUT_DIR
        # OUT_DIR/ns-space-friction-to-zero.png (1600x1000), the exact layer of jars, ribbons and sandglass, and OUT_DIR/counts.json

A ribbon is the frictionless one plus sqrt(friction) * away(s): the theorem bounds the distance by C * sqrt(friction), at every place.
Asserted at every place: the same start; the second ribbon is closer to the third than the first is; sand is left in the upper bulb.
"""
import json
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bpy  # noqa: E402
from mathutils import Vector  # noqa: E402
import blockout_classics as C  # noqa: E402
import blockout_ns_plane_global as P  # noqa: E402  (the same workshop)
import blockout_ns_space_short_time as G  # noqa: E402  (its sandglass)
import blockout_ns_space_slow as L  # noqa: E402  (its lathe)
import exact  # noqa: E402
import scene as S  # noqa: E402

NAME = "ns-space-friction-to-zero"
TOP, R, HIGH, LEVEL = 0.5, 0.165, 0.68, 0.6                  # table; a jar: radius, height, height of the liquid
FOOT = TOP + 0.05
JARS = [("thick", -0.3, 0.09), ("thin", 0.12, 0.0036), ("none", 0.54, 0.0)]      # place, friction
LIQUID = {"thick": (0.9, 0.79, 0.52), "thin": (0.86, 0.9, 0.82), "none": (0.8, 0.91, 0.95)}
VIOLET, GLASS, GLASS_L, OAK, OAK_D, SCARF, CREAM, FROST, PALE = (0.44, 0.22, 0.6), (0.72, 0.84, 0.88), (0.93, 0.97, 0.98), (0.6, 0.42, 0.26), (0.44, 0.29, 0.17), (0.15, 0.5, 0.48), (0.96, 0.92, 0.82), (0.86, 0.93, 0.97), (0.9, 0.95, 0.97)
END = 1.0


def still(s):
    """The ribbon without friction: down in a loosening screw, seen from the front as a sway. Many narrow turns: with two wide ones it looked like the digit 3."""
    a = 0.4 + 2 * math.pi * 3.1 * s
    r = 0.022 + 0.05 * math.sin(math.pi * min(1, 0.62 * s + 0.02))
    return Vector((r * math.sin(a) - 0.022 * math.sin(0.4), 0.5 * r * math.cos(a), -0.5 * s))


def away(s):
    """Where friction pulls it; 0 at the start and nowhere else."""
    return Vector((-0.2 * s ** 1.2, 0.02 * s, 0.34 * s ** 1.3))


def jars():
    over = []
    for name, x, nu in JARS:
        at = (x, 0, FOOT)
        L.lathe(f"jar-{name}", [(R, 0.0), (R, HIGH)], GLASS_L, at, half=True)
        L.lathe(f"liquid-{name}", [(R - 0.004, 0.0), (R - 0.004, LEVEL)], LIQUID[name], at, half=True)
        S.cyl(f"bottom-{name}", (x, 0, FOOT + 0.006), R, 0.012, GLASS)
        C.torus(f"lip-{name}", (x, 0, FOOT + HIGH), R, 0.008, GLASS)
        C.torus(f"level-{name}", (x, 0, FOOT + LEVEL), R - 0.004, 0.0035, GLASS)
        for s in (-1, 1):
            S.capsule(f"edge-{name}{s}", (x + s * R, 0, FOOT), (x + s * R, 0, FOOT + HIGH), 0.006, GLASS)
        start = Vector((x, -0.01, FOOT + LEVEL - 0.02))
        pts = [start + still(END * i / 80) + math.sqrt(nu) * away(END * i / 80) for i in range(81)]
        assert all(math.hypot(p.x - x, p.y) < R - 0.02 and p.z > FOOT + 0.03 for p in pts), "the ribbon lies in its jar"
        C.tube(f"ribbon-{name}", pts, 0.0115, VIOLET, [1 - 0.75 * i / 80 for i in range(81)])
        S.sphere(f"drop-{name}", start, (0.018, 0.018, 0.018), VIOLET)
        over += [f"{k}-{name}" for k in ("jar", "liquid", "bottom", "lip", "level", "ribbon", "drop")] + [f"edge-{name}{s}" for s in (-1, 1)]
    far = {}
    for name, _, nu in JARS:
        far[name] = [(math.sqrt(nu) * away(END * i / 100)).length for i in range(101)]
    assert all(far[n][0] == 0 for n in far) and all(0 < far["thin"][i] < 0.25 * far["thick"][i] for i in range(1, 101)), "less friction, closer, at every place"
    # the rack: a base board, two posts, a rail behind the jars
    mid = (JARS[0][1] + JARS[-1][1]) / 2
    S.box("rack-base", (mid, 0, TOP + 0.02), (1.36, 0.44, 0.04), OAK, bevel=0.008)
    for s in (-1, 1):
        S.box(f"rack-post{s}", (mid + s * 0.645, 0.1, TOP + 0.36), (0.05, 0.08, 0.66), OAK_D, bevel=0.006)
    S.box("rack-rail", (mid, 0.2, TOP + 0.56), (1.34, 0.03, 0.06), OAK_D, bevel=0.006)
    over += ["rack-base", "rack-post-1", "rack-post1", "rack-rail"]      # what the jars stand on and lean at is exact too
    return over, {n: round(max(v), 4) for n, v in far.items()}


def world(name):
    bpy.context.view_layer.update()
    return bpy.data.objects[name].matrix_world.translation.copy()


def build():
    C.start(False)
    P.EVENING = FROST
    P.room()
    for o in list(bpy.data.objects):
        if o.name.startswith(("floorpot", "basket", "tree")):
            bpy.data.objects.remove(o, do_unlink=True)
    S.bench(TOP, (3.0, 1.0), y=0.0)
    over, far = jars()
    # Tlatoāni at the left behind the table, one hand at the post of the rack
    C.tla((-1.02, 0.42, 0), 1.36, facing=14, aim_r=(24, 10, 0), aim_l=(84, 10, 0), tail=-56)
    body = bpy.data.objects["tla-body"]
    for k in range(2):
        o = C.torus(f"tla-scarf{k}", (0, -0.03, 0.735 - 0.055 * k), 0.155 + 0.012 * k, 0.042, SCARF if k else CREAM, rot=(8, 0, 0))
        o.parent = body
    print("hand", [round(v, 2) for v in world("tla-hand1")])
    # the sandglass in front of the rack's right end, and Mācron with the pipette
    before = {o.name for o in bpy.data.objects}
    G.TOP = TOP
    _, up = G.sandglass(0.93, -0.3)
    assert 0.2 < up < 0.95, "sand is left in the upper bulb"
    over += [o.name for o in bpy.data.objects if o.name not in before]
    S.box("stand", (1.22, 0.02, TOP + 0.09), (0.36, 0.34, 0.18), OAK, bevel=0.012)
    C.mac((1.22, 0.0, TOP + 0.18), 0.5, facing=-22, aim_r=(96, 6, 0), aim_l=(20, 20, 0), mood="happy")
    d = world("mac-hand_r")
    S.capsule("pipette", d + Vector((-0.01, -0.02, 0.05)), d + Vector((-0.02, -0.03, -0.11)), 0.011, PALE)
    S.sphere("pipette-ball", d + Vector((-0.01, -0.02, 0.085)), (0.022, 0.022, 0.034), C.TEAL)
    for o in bpy.data.objects:
        if o.name.startswith(("ribbon", "drop", "jar", "liquid", "lip", "level", "edge", "glass", "sand", "bottom", "pipette", "shelf", "pot", "leaf")):
            o.display.show_shadows = False
    return over, far, up


if __name__ == "__main__":
    os.makedirs(C.OUT, exist_ok=True)
    over, far, up = build()
    C.SKY = FROST
    bpy.context.scene.display.light_direction = Vector((0.25, 0.2, 0.95)).normalized()
    C.shot(NAME, (-0.06, -3.3, 1.4), (-0.06, 0.1, 0.9), 37)
    things = [f"ribbon-{n}" for n, _, _ in JARS] + ["sand-up", "sand-down"]
    seen = {k: v["part_seen"] for k, v in exact.layers(C.OUT, NAME, things, over, bare=over).items()}
    print("farthest", far, seen)
    assert min(seen.values()) > 0.8
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump({"jars": 3, "ribbons": 3, "farthestFromFrictionlessM": far, "sandHeightInUpperBulb": up, "partSeen": seen, "size_px": [S.W, S.H]}, f, indent=1)
    print("ok:blockout", NAME)
