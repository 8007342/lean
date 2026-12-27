"""Block-out for the hero of `ns-plane-friction-to-zero`: three trays, three traces from the same start, closer and closer to the one on glass.

    blender-python lean/art/tools/blockout_ns_plane_friction_to_zero.py OUT_DIR
        # OUT_DIR/ns-plane-friction-to-zero.png (1600x1000), the exact layer of traces and pucks, and OUT_DIR/counts.json

A trace is glass(s) + friction * away(s), where away grows from 0 along the tray. Asserted at every place: same start; the trace in oil is
closer to the one on glass than the trace in syrup; none of the three is equal to another behind the start.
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
import exact  # noqa: E402
import scene as S  # noqa: E402

NAME = "ns-plane-friction-to-zero"
TOP, HALF, Y0, LEN = 0.5, 0.31, -0.98, 1.95                  # table; half the width of a tray; its near end; its length
TRAYS = [("syrup", -0.78, 1.0), ("oil", 0.0, 0.11), ("glass", 0.78, 0.0)]     # place, friction
LIQUID = {"syrup": (0.62, 0.3, 0.09), "oil": (0.93, 0.8, 0.42), "glass": (0.8, 0.9, 0.93)}
LINE = {"syrup": (0.98, 0.82, 0.5), "oil": (0.6, 0.42, 0.12), "glass": (0.25, 0.42, 0.52)}
OAK, OAK_D, PUCK, PUCK_D, PAPER, SCARF, CREAM, CAN, FROST = (0.6, 0.42, 0.26), (0.44, 0.29, 0.17), (0.75, 0.25, 0.22), (0.55, 0.16, 0.15), (0.95, 0.96, 0.95), (0.15, 0.5, 0.48), (0.96, 0.92, 0.82), (0.72, 0.55, 0.25), (0.86, 0.93, 0.97)


def glass(s):
    return 0.2 * math.sin(1.75 * s)


def away(s):
    return -0.42 * s ** 1.15


def trace(friction, s):
    """Sideways place at the part s of the way."""
    return glass(s) + friction * away(s)


def trays():
    S.bench(TOP, (2.62, 2.25), y=Y0 + LEN / 2 + 0.02)
    over, end = [], 0.86
    for name, x, nu in TRAYS:
        mid = Y0 + LEN / 2
        S.box(f"tray-{name}", (x, mid, TOP + 0.012), (2 * HALF, LEN, 0.024), LIQUID[name], bevel=0)
        if name != "glass":                                  # the bare glass plate has no rim: there is no liquid on it
            for s in (-1, 1):
                S.box(f"rim-{name}{s}", (x + s * (HALF + 0.018), mid, TOP + 0.03), (0.036, LEN + 0.07, 0.06), OAK, bevel=0.006)
                S.box(f"rimend-{name}{s}", (x, mid + s * (LEN / 2 + 0.018), TOP + 0.03), (2 * HALF, 0.036, 0.06), OAK, bevel=0.006)
        at = lambda s: Vector((x - 0.02 + trace(nu, s), Y0 + 0.12 + (LEN - 0.24) * s, TOP + 0.026))
        pts = [at(end * i / 60) for i in range(61)]
        C.tube(f"trace-{name}", pts, 0.009, LINE[name])
        S.cyl(f"start-{name}", at(0) + Vector((0, 0, 0.001)), 0.022, 0.004, LINE[name])
        S.cyl(f"puck-{name}", at(end) + Vector((0, 0, 0.018)), 0.052, 0.036, PUCK)
        S.cyl(f"puck-top-{name}", at(end) + Vector((0, 0, 0.038)), 0.034, 0.006, PUCK_D)
        over += [f"trace-{name}", f"start-{name}", f"puck-{name}", f"puck-top-{name}"]
        assert all(abs(p.x - x) < HALF - 0.05 for p in pts), "the trace lies in its tray"
    for i in range(1, 101):
        s = end * i / 100
        a, b, c = (trace(nu, s) for _, _, nu in TRAYS)
        assert 0 < abs(b - c) < 0.2 * abs(a - c), "oil is closer to glass than syrup is, and no two are equal"
    assert len({round(trace(nu, 0), 12) for _, _, nu in TRAYS}) == 1, "the same start"
    return over, end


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
    over, end = trays()
    # Tlatoāni behind the table holds up the tracing paper with the last two traces on it
    C.tla((0.36, 1.42, 0), 1.36, facing=0, aim_r=(112, -8, 0), aim_l=(112, -8, 0), tail=-58)
    body = bpy.data.objects["tla-body"]
    for k in range(2):
        o = C.torus(f"tla-scarf{k}", (0, -0.03, 0.735 - 0.055 * k), 0.155 + 0.012 * k, 0.042, SCARF if k else CREAM, rot=(8, 0, 0))
        o.parent = body
    a, b = world("tla-hand-1"), world("tla-hand1")
    mid = (a + b) / 2 + Vector((0, -0.05, -0.085))
    w, h = 0.5, 0.28
    S.box("paper", mid, (w, 0.006, h), PAPER, bevel=0)
    for name, _, nu in TRAYS[1:]:                            # both on the same place, lying on their side, at the scale of the sheet
        pts = [mid + Vector((-0.2 + 0.4 * i / 40, -0.006 - (0.002 if nu else 0), -0.09 + 0.85 * trace(nu, end * i / 40))) for i in range(41)]
        C.tube(f"copy-{name}", pts, 0.0045, LINE[name])
        over.append(f"copy-{name}")
    over.append("paper")
    # Mācron on the table corner at the left with the oil can
    C.mac((-1.19, 0.86, TOP), 0.5, facing=24, aim_r=(20, 18, 0), aim_l=(70, 8, 0), mood="happy")
    m = world("mac-hand_l")
    q = m + Vector((0.0, -0.05, -0.03))
    S.cyl("can", q, 0.05, 0.08, CAN)
    bpy.ops.mesh.primitive_cone_add(vertices=32, radius1=0.05, radius2=0.012, depth=0.05, location=q + Vector((0, 0, 0.065)))
    S._finish(bpy.context.active_object, "can-top", CAN)
    S.capsule("can-spout", q + Vector((0, 0, 0.085)), q + Vector((0.09, -0.03, 0.13)), 0.007, CAN)
    for o in bpy.data.objects:
        if o.name.startswith(("trace", "start", "paper", "copy", "can", "plank", "shelf", "pot", "leaf")):
            o.display.show_shadows = False
    print("hands", [round(v, 2) for v in a], [round(v, 2) for v in b])
    return over, end


if __name__ == "__main__":
    os.makedirs(C.OUT, exist_ok=True)
    over, end = build()
    C.SKY = FROST
    bpy.context.scene.display.light_direction = Vector((0.3, 0.25, 0.92)).normalized()
    C.shot(NAME, (0.0, -2.95, 2.45), (0.0, 0.3, 0.62), 36)
    things = [f"{k}-{n}" for n, _, _ in TRAYS for k in ("trace", "puck")] + ["copy-oil", "copy-glass", "paper"]
    seen = {k: v["part_seen"] for k, v in exact.layers(C.OUT, NAME, things, over, bare=over).items()}
    print(seen)
    assert min(v for k, v in seen.items() if not k.startswith(("copy", "puck"))) > 0.85, "nothing hides a trace"
    assert min(seen[f"puck-{n}"] for n, _, _ in TRAYS) > 0.6      # its own darker top covers a part of each puck
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump({"trays": 3, "traces": 3, "pucks": 3, "farthestFromGlassM": {n: round(max(abs(trace(nu, end * i / 100) - glass(end * i / 100)) for i in range(101)), 3) for n, _, nu in TRAYS}, "partSeen": seen, "size_px": [S.W, S.H]}, f, indent=1)
    print("ok:blockout", NAME)
