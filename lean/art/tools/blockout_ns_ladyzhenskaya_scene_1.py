"""Block-out for scene 1 of `ns-ladyzhenskaya`: two bands of rake lines, at a right angle, cross on the tall mound.

    blender-python lean/art/tools/blockout_ns_ladyzhenskaya_scene_1.py OUT_DIR

The lines follow the surface, so they climb over the mound. Asserted: exactly two directions, at a right angle, and both bands cross the top.
"""
import json
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bpy  # noqa: E402
from mathutils import Vector  # noqa: E402
import blockout_classics as C  # noqa: E402
import blockout_ns_ladyzhenskaya as H  # noqa: E402  (the hero: its sand garden and colours)
import courtyard as yard  # noqa: E402
import exact  # noqa: E402
import scene as S  # noqa: E402

NAME = "ns-ladyzhenskaya-scene-1"
AT, A, W, LINES, STEP = Vector((0.22, -0.02, 0)), 0.46, 0.19, 9, 0.075


def height(x, y):
    return A * math.exp(-((x - AT.x) ** 2 + (y - AT.y) ** 2) / 2 / W / W)


def band(name, along_x):
    lines = []
    for k in range(LINES):
        off = STEP * (k - (LINES - 1) / 2)
        a, b = (-1.62, 1.72) if along_x else (-1.06, 1.14)
        pts = []
        for i in range(121):
            s = a + (b - a) * i / 120
            x, y = (s, AT.y + off) if along_x else (AT.x + off, s)
            pts.append(Vector((x, y, H.BED + height(x, y) - 0.002)))
        C.tube(f"{name}{k}", pts, 0.0085, H.SAND_D)
        lines.append(((pts[-1] - pts[0]).normalized(), off))
    return lines


def build():
    C.start(False)
    H.garden()
    for o in list(bpy.data.objects):                         # the hero's lines go: here there are only two bands
        if o.name.startswith("rake-line"):
            bpy.data.objects.remove(o, do_unlink=True)
    C.heap("mound", AT.x, AT.y, A, W, H.SAND_L, H.BED)
    u, v = band("line-x", True), band("line-y", False)
    assert all(abs(p.dot(q)) < 1e-6 for p, _ in u for q, _ in v), "two directions, at a right angle"
    assert all(p.dot(u[0][0]) > 1 - 1e-6 for p, _ in u) and all(q.dot(v[0][0]) > 1 - 1e-6 for q, _ in v), "only two"
    assert any(abs(o) < 1e-9 for _, o in u) and any(abs(o) < 1e-9 for _, o in v), "one line of each band crosses the top"
    C.tla((-0.8, 1.0, H.BED), 1.25, facing=14, aim_r=(78, -4, 0), aim_l=(20, 10, 0), tail=-58)
    yard.tail_out(1)                                         # the rake is on the other side
    head = bpy.data.objects["tla-head"]
    o = S.cyl("hat-brim", (0, 0.02, 0.2), 0.43, 0.022, H.STRAW)
    o.parent, o.rotation_euler = head, (math.radians(-6), 0, 0)
    S.sphere("hat-top", (0, 0.03, 0.235), (0.235, 0.225, 0.15), H.STRAW).parent = head
    C.torus("hat-band", (0, 0.03, 0.245), 0.232, 0.014, H.STRAW_D).parent = head
    h = H.world("tla-hand-1") + Vector((0, -0.04, 0))
    foot = Vector((h.x - 0.12, h.y - 0.02, H.BED + 0.05))
    S.capsule("rake-stick", foot, foot + (h - foot) * 1.3, 0.014, H.WOOD)
    S.box("rake-head", foot, (0.36, 0.035, 0.035), H.WOOD_D, bevel=0.006)
    for k in range(7):
        S.capsule(f"rake-tooth{k}", foot + Vector((-0.15 + 0.05 * k, 0, 0)), foot + Vector((-0.15 + 0.05 * k, -0.01, -0.055)), 0.008, H.WOOD_D)
    C.mac((1.1, 0.85, H.BED), 0.56, facing=-30, aim_r=(20, 16, 0), aim_l=(20, 16, 0), mood="happy")
    for o in bpy.data.objects:
        if o.name.startswith(("line-", "hat", "house", "roof", "hedge")):
            o.display.show_shadows = False
    return [o.name for o in bpy.data.objects if o.name.startswith(("line-", "mound"))]


if __name__ == "__main__":
    S.W, S.H = 1200, 750
    os.makedirs(C.OUT, exist_ok=True)
    over = build()
    C.SKY = H.SKY
    bpy.context.scene.display.light_direction = Vector((0.4, 0.2, 0.9)).normalized()
    C.shot(NAME, (0.08, -3.2, 1.75), (0.08, 0.2, 0.52), 37)
    seen = {k: v["part_seen"] for k, v in exact.layers(C.OUT, NAME, ["mound"], over, bare=over).items()}
    print(seen)
    gap = exact.apart(C.OUT, NAME)
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump({"directions": 2, "linesInEach": LINES, "angleDegrees": 90, "mounds": 1, "partSeen": seen, "gapToTheFriends_px": gap, "size_px": [S.W, S.H]}, f, indent=1)
    print("ok:blockout", NAME)
