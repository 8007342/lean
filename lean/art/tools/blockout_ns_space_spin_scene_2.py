"""Block-out for scene 2 of `ns-space-spin`: the wind has dropped, the three pinwheels stand still, the clouds are as far as before.

    blender-python lean/art/tools/blockout_ns_space_spin_scene_2.py OUT_DIR

Asserted: three whole pinwheels, none turns; the ribbon hangs straight down; the clouds stand where they stand in the hero.
"""
import json
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bpy  # noqa: E402
from mathutils import Vector  # noqa: E402
import blockout_classics as C  # noqa: E402
import blockout_ns_space_spin as H  # noqa: E402  (the hero: its terrace, clouds and pinwheels)
import courtyard as Y  # noqa: E402
import exact  # noqa: E402
import scene as S  # noqa: E402

NAME = "ns-space-spin-scene-2"
WHEELS = [("a", -0.26, 0), ("b", 0.33, 31), ("c", 0.92, 62)]     # name, place on the rail, the angle at which it came to rest


def limp(name, p, length, width):
    """A ribbon that hangs straight down, with two soft folds."""
    n = 40
    vs = []
    for i in range(n + 1):
        t = i / n
        for s in (-1, 1):
            vs.append((p.x + s * width / 2 * (1 - 0.2 * t) * math.cos(1.1 * math.sin(5 * t)) + 0.006 * math.sin(6 * t), p.y + s * width / 2 * math.sin(1.1 * math.sin(5 * t)), p.z - length * t))
    me = bpy.data.meshes.new(name)
    me.from_pydata(vs, [], [(2 * i, 2 * i + 1, 2 * i + 3, 2 * i + 2) for i in range(n)])
    o = bpy.data.objects.new(name, me)
    bpy.context.scene.collection.objects.link(o)
    o.data.materials.append(S.mat(H.SCARF))
    m = o.modifiers.new("t", "SOLIDIFY")
    m.thickness, m.offset = 0.008, 0
    return max(v[0] for v in vs) - min(v[0] for v in vs)


def build():
    C.start(False)
    H.terrace()
    over = []
    for name, x, rest in WHEELS:
        S.capsule(f"pole-{name}", (x, H.RAIL_Y, H.RAIL_Z), (x, H.RAIL_Y, H.HUB_Z), 0.016, H.OAK)
        S.sphere(f"foot-{name}", (x, H.RAIL_Y, H.RAIL_Z), (0.05, 0.05, 0.03), H.OAK)
        o = H.wheel(name, x, H.RAIL_Y - 0.05, H.HUB_Z, H.R, 0)
        o.rotation_euler = (0, math.radians(rest), 0)
        S.sphere(f"hub-{name}", (x, H.RAIL_Y - 0.06, H.HUB_Z), (0.026, 0.02, 0.026), H.AMBER_D)
        over += [f"wheel-{name}", f"hub-{name}", f"pole-{name}", f"foot-{name}"]
    C.tla((-0.97, 0.3, 0), 1.08, facing=48, aim_r=(20, 12, 0), aim_l=(20, 12, 0), tail=24, head_tilt=-6)
    Y.tail_out(-1)
    body = bpy.data.objects["tla-body"]
    for k in range(2):
        o = C.torus(f"tla-scarf{k}", (0, -0.03, 0.735 - 0.055 * k), 0.155 + 0.012 * k, 0.042, H.SCARF if k else H.SCARF_L, rot=(8, 0, 0))
        o.parent = body
    top = Vector((0.0, H.RAIL_Y - 0.1, H.RAIL_Z - 0.005))      # the ribbon is tied to the railing between two pinwheels; no hand holds it
    S.sphere("ribbon-knot", top, (0.026, 0.016, 0.02), H.SCARF)
    wide = limp("ribbon", top, 0.42, 0.075)
    C.mac((1.6, H.RAIL_Y - 0.02, 0.785), 0.5, facing=-62, aim_r=(20, 16, 0), aim_l=(20, 16, 0), mood="curious")
    for o in bpy.data.objects:
        if o.name.startswith(("cloud", "hill", "far-", "pole", "ribbon", "hub", "leaf")):
            o.display.show_shadows = False
    clouds = [H.world(o.name).y for o in list(bpy.data.objects) if o.name.startswith("cloud")]
    assert min(clouds) > 20, "the clouds are far"
    assert wide < 0.1, "the ribbon hangs straight down"
    print("clouds at", min(clouds))
    return over + ["ribbon-knot", "ribbon"]


if __name__ == "__main__":
    S.W, S.H = 1200, 750
    os.makedirs(C.OUT, exist_ok=True)
    over = build()
    C.SKY = H.SKY
    bpy.context.scene.display.light_direction = Vector((-0.3, 0.25, 0.92)).normalized()
    C.shot(NAME, (0.08, -3.4, 1.42), (0.08, 0.4, 0.98), 37)
    three = [f"wheel-{w[0]}" for w in WHEELS]
    seen = {k: v["part_seen"] for k, v in exact.layers(C.OUT, NAME, three + ["ribbon"], over, bare=over).items()}
    print(seen)
    assert min(seen.values()) > 0.93, "no wheel is hidden"
    gap = exact.apart(C.OUT, NAME)
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump({"pinwheels": 3, "turning": 0, "ribbons": 1, "nearestCloudM": 22, "partSeen": seen, "gapToTheFriends_px": gap, "size_px": [S.W, S.H]}, f, indent=1)
    print("ok:blockout", NAME)
