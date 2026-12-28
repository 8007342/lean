"""Block-out for scene 1 of `ns-plane-friction-to-zero`: on two sheets the traces with and without friction; a string joins the two ends.

    blender-python lean/art/tools/blockout_ns_plane_friction_to_zero_scene_1.py OUT_DIR

Both traces of a sheet start at the same point and stop at the same time. Asserted: the blue trace is the same on both sheets, and the
distance is proportional to the friction, so the string for the thinner oil is shorter in the same ratio.
"""
import json
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bpy  # noqa: E402
from mathutils import Vector  # noqa: E402
import blockout_classics as C  # noqa: E402
import blockout_ns_plane_friction_to_zero as H  # noqa: E402  (the hero: its workshop and colours)
import courtyard as Y  # noqa: E402
import exact  # noqa: E402
import scene as S  # noqa: E402

NAME = "ns-plane-friction-to-zero-scene-1"
WIDE, DEEP, Y0, FAR = 0.98, 0.94, -0.12, 4.2                 # a sheet; its middle; distance at the end for friction 1
SHEETS = [("thick", -0.56, 0.11), ("thin", 0.56, 0.044)]     # place, friction of the oil
BLUE, BROWN, RED, SHEET = (0.2, 0.42, 0.62), (0.66, 0.44, 0.12), (0.82, 0.14, 0.2), (0.93, 0.95, 0.94)


def still(s):
    return Vector((-0.4 + 0.74 * s, -0.33 + 0.1 * math.sin(2.2 * s), 0))


def apart(nu, s):
    return FAR * nu * s ** 1.4 * Vector((-0.6, 0.8, 0))      # sideways, and back: with friction the puck does not get so far


def build():
    C.start(False)
    H.P.EVENING = H.FROST
    H.P.room()
    for o in list(bpy.data.objects):
        if o.name.startswith(("floorpot", "basket", "tree")):
            bpy.data.objects.remove(o, do_unlink=True)
    S.bench(H.TOP, (2.4, 1.5), y=0.02)
    over, length = [], {}
    for name, x, nu in SHEETS:
        S.box(f"sheet-{name}", (x, Y0, H.TOP + 0.006), (WIDE, DEEP, 0.012), SHEET, bevel=0)
        at = lambda v, z=0.016: Vector((x, Y0, H.TOP + z)) + v
        a = [at(still(i / 60)) for i in range(61)]
        b = [at(still(i / 60) + apart(nu, i / 60)) for i in range(61)]
        assert (a[0] - b[0]).length == 0 and all((p - q).length > 0 for p, q in zip(a[1:], b[1:])), "the same start, then apart"
        assert (b[-1] - b[0]).length < 0.95 * (a[-1] - a[0]).length, "with friction the puck ends nearer to the start"
        assert all(abs(p.y - Y0) < DEEP / 2 - 0.05 for p in a + b)
        C.tube(f"blue-{name}", a, 0.008, BLUE)
        C.tube(f"brown-{name}", b, 0.008, BROWN)
        S.cyl(f"start-{name}", a[0], 0.02, 0.008, H.OAK_D)
        for n, p, c in (("blue", a[-1], BLUE), ("brown", b[-1], BROWN)):
            S.cyl(f"end-{n}-{name}", p + Vector((0, 0, 0.012)), 0.036, 0.03, c)
        u, v = a[-1] + Vector((0, 0, 0.032)), b[-1] + Vector((0, 0, 0.032))
        S.capsule(f"string-{name}", u, v, 0.0085, RED)
        length[name] = (u - v).length
        over += [f"{k}-{name}" for k in ("sheet", "blue", "brown", "start", "end-blue", "end-brown", "string")]
    assert abs(length["thin"] / length["thick"] - SHEETS[1][2] / SHEETS[0][2]) < 1e-3, "the distance shrinks with the friction, in the same ratio"
    C.tla((-0.5, 1.98, 0), 1.14, facing=10, aim_r=(20, 10, 0), aim_l=(20, 10, 0), tail=58)
    Y.tail_out(-1, 1.4)
    body = bpy.data.objects["tla-body"]
    for k in range(2):
        o = C.torus(f"tla-scarf{k}", (0, -0.03, 0.735 - 0.055 * k), 0.155 + 0.012 * k, 0.042, H.SCARF if k else H.CREAM, rot=(8, 0, 0))
        o.parent = body
    C.mac((0.66, 0.69, H.TOP), 0.5, facing=-14, aim_r=(20, 16, 0), aim_l=(20, 16, 0), mood="happy")
    for o in bpy.data.objects:
        if o.name in over or o.name.startswith(("plank", "shelf", "pot", "leaf")):
            o.display.show_shadows = False
    return over, [f"{k}-{n}" for n in ("thick", "thin") for k in ("blue", "brown", "string")], {"sheets": 2, "strings": 2, "stringLengthsM": {k: round(v, 3) for k, v in length.items()}, "frictions": {n: nu for n, _, nu in SHEETS}}


if __name__ == "__main__":
    S.W, S.H = 1200, 750
    os.makedirs(C.OUT, exist_ok=True)
    over, ask, facts = build()
    C.SKY = H.FROST
    bpy.context.scene.display.light_direction = Vector(((0.2, 0.2, 0.96))).normalized()
    C.shot(NAME, (0.0, -2.7, 2.3), (0.0, 0.22, 0.66), 36)
    seen = {k: v["part_seen"] for k, v in exact.layers(C.OUT, NAME, ask, over, bare=over).items()}
    print(seen)
    assert min(seen.values()) > 0.7
    gap = exact.apart(C.OUT, NAME)
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump({**facts, "partSeen": seen, "gapToTheFriends_px": gap, "size_px": [S.W, S.H]}, f, indent=1)
    print("ok:blockout", NAME)
