"""Block-out for scene 1 of `ns-space-helicity`: two linked rings, two rings that are not linked, and the corkscrew cylinder.

    blender-python lean/art/tools/blockout_ns_space_helicity_scene_1.py OUT_DIR

For a flow that spins only inside two thin rings the helicity is a whole number times the two strengths; the number is the linking number.
Asserted with the integral of Gauss: it is 1 or -1 for the first pair, and 0 for the second.
"""
import json
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bpy  # noqa: E402
from mathutils import Vector  # noqa: E402
import blockout_classics as C  # noqa: E402
import blockout_ns_space_helicity as H  # noqa: E402  (the hero: its alcove, ribbon and glass)
import courtyard as K  # noqa: E402
import exact  # noqa: E402
import scene as S  # noqa: E402

NAME = "ns-space-helicity-scene-1"
R, Z, Y = 0.15, H.TOP + 0.27, -0.2
TEAL, VIOLET = (0.1, 0.55, 0.55), (0.52, 0.36, 0.72)
RINGS = [("a", -0.64, 0, TEAL), ("b", -0.47, 52, VIOLET), ("c", -0.06, 0, TEAL), ("d", 0.33, 52, VIOLET)]      # place, tilt away from the upright


def ring(x, tilt, n=240):
    a = math.radians(tilt)
    return [Vector((x + R * math.cos(t), Y - R * math.sin(t) * math.sin(a), Z + R * math.sin(t) * math.cos(a))) for t in (2 * math.pi * i / n for i in range(n))]


def linking(p, q):
    s = 0.0
    for i in range(len(p)):
        a, da = p[i], p[(i + 1) % len(p)] - p[i]
        for j in range(len(q)):
            d = a - q[j]
            s += da.cross(q[(j + 1) % len(q)] - q[j]).dot(d) / d.length ** 3
    return s / (4 * math.pi)


def build():
    C.start(False)
    H.alcove()
    H.glasses()
    for o in list(bpy.data.objects):                         # one cylinder is enough here, and no mirror
        if o.name.startswith("mirror") or "-right" in o.name:
            bpy.data.objects.remove(o, do_unlink=True)
    over = [o.name for o in bpy.data.objects if "-left" in o.name]
    for n in over:
        bpy.data.objects[n].location += Vector((H.X + 1.0, 0.12, 0))
    p = {}
    for name, x, tilt, c in RINGS:
        p[name] = ring(x, tilt)
        low = Vector((x, Y + R * math.sin(math.radians(tilt)), Z - R * math.cos(math.radians(tilt))))
        C.torus(f"ring-{name}", (x, Y, Z), R, 0.017, c, rot=(90 + tilt, 0, 0))
        S.capsule(f"stick-{name}", (low.x, low.y, H.TOP + 0.02), low, 0.007, H.OAK)
        S.cyl(f"stickfoot-{name}", (low.x, low.y, H.TOP + 0.01), 0.045, 0.02, H.OAK)
        over += [f"ring-{name}", f"stick-{name}", f"stickfoot-{name}"]
    one, two = linking(p["a"], p["b"]), linking(p["c"], p["d"])
    print("linking", round(one, 3), round(two, 3))
    assert abs(abs(one) - 1) < 0.05 and abs(two) < 0.02, "the first pair is linked once, the second is not"
    assert min((a - b).length for a in p["a"][::4] for b in p["b"][::4]) > 0.045, "the rings do not touch"
    S.box("step", (0.05, 1.0, 0.45), (1.5, 0.46, 0.9), H.OAK, bevel=0.012)
    C.tla((0.05, 0.98, 0.9), 0.8, facing=8, aim_r=(20, 10, 0), aim_l=(20, 10, 0), tail=58)
    K.tail_out(-1, 1.4)
    body = bpy.data.objects["tla-body"]
    for k in range(2):
        o = C.torus(f"tla-scarf{k}", (0, -0.03, 0.735 - 0.055 * k), 0.155 + 0.012 * k, 0.042, H.SCARF if k else H.CREAM, rot=(8, 0, 0))
        o.parent = body
    C.mac((-1.12, 0.0, H.TOP), 0.5, facing=26, aim_r=(20, 16, 0), aim_l=(20, 16, 0), mood="curious")
    for o in bpy.data.objects:
        if o.name in over or o.name.startswith(("window", "bar", "plank")):
            o.display.show_shadows = False
    return over, [f"ring-{r[0]}" for r in RINGS], {"rings": 4, "linkedPairs": 1, "linkingNumbers": [round(one), round(two)], "cylinders": 1}


if __name__ == "__main__":
    S.W, S.H = 1200, 750
    os.makedirs(C.OUT, exist_ok=True)
    over, ask, facts = build()
    C.SKY = H.SNOW
    bpy.context.scene.display.light_direction = Vector(((0.15, 0.2, 0.96))).normalized()
    C.shot(NAME, (-0.02, -3.1, 1.35), (-0.02, 0.1, 0.8), 37)
    seen = {k: v["part_seen"] for k, v in exact.layers(C.OUT, NAME, ask, over, bare=over).items()}
    print(seen)
    assert min(seen.values()) > 0.8
    gap = exact.apart(C.OUT, NAME)
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump({**facts, "partSeen": seen, "gapToTheFriends_px": gap, "size_px": [S.W, S.H]}, f, indent=1)
    print("ok:blockout", NAME)
