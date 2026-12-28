"""Block-out for scene 2 of `ns-plane-frictionless`: a spiral that tightens quickly and stays on the ice; a chalk line that runs into the bank.

    blender-python lean/art/tools/blockout_ns_plane_frictionless_scene_2.py OUT_DIR

Asserted: every point of the spiral lies on the ice, it gets tighter all the way and has an end; Mācron stands beside it; only the chalk line reaches the bank.
"""
import json
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bpy  # noqa: E402
from mathutils import Vector  # noqa: E402
import blockout_classics as C  # noqa: E402
import blockout_ns_plane_frictionless as H  # noqa: E402  (the hero: its garden and colours)
import courtyard as Y  # noqa: E402
import exact  # noqa: E402
import scene as S  # noqa: E402

NAME = "ns-plane-frictionless-scene-2"
MID, R0, R1, TURNS = Vector((0.72, 0.06, 0)), 0.92, 0.16, 3.4          # the spiral: middle, first and last radius, turns
CHALK, FROM, TO = (0.8, 0.2, 0.42), Vector((-0.63, -0.8, 0)), Vector((-0.86, 1.4, 0))


def spiral(t):
    """t from 0 to 1; the radius falls by the same factor in each turn."""
    a = math.radians(205) + 2 * math.pi * TURNS * t
    r = R0 * (R1 / R0) ** t
    return MID + Vector((r * math.cos(a), r * math.sin(a), 0))


def band(name, pts, w, color):
    vs = []
    for i, p in enumerate(pts):
        u = (pts[min(i + 1, len(pts) - 1)] - pts[max(i - 1, 0)]).normalized()
        s = Vector((-u.y, u.x, 0)) * (w[i] if isinstance(w, list) else w)
        vs += [p + s + Vector((0, 0, 0.002)), p - s + Vector((0, 0, 0.002))]
    me = bpy.data.meshes.new(name)
    me.from_pydata(vs, [], [(2 * i, 2 * i + 1, 2 * i + 3, 2 * i + 2) for i in range(len(pts) - 1)])
    o = bpy.data.objects.new(name, me)
    bpy.context.scene.collection.objects.link(o)
    o.data.materials.append(S.mat(color))


def build():
    C.start(False)
    H.POND, H.RADII = Vector((0.2, 0.0, 0)), (2.15, 1.5)
    H.garden()
    n = 700
    pts = [spiral(i / n) for i in range(n + 1)]
    band("spiral", pts, [0.026 - 0.01 * i / n for i in range(n + 1)], H.TRACE)
    assert all(H.on_ice(p, 0.15) for p in pts), "the spiral stays on the ice"
    rad = [(p - MID).length for p in pts]
    assert all(b < a for a, b in zip(rad, rad[1:])) and rad[-1] > 0.1, "tighter all the way, and it has a last radius that is not 0"
    line = [FROM.lerp(TO, i / 80) for i in range(81)]
    band("chalk-line", line, 0.02, CHALK)
    assert H.on_ice(FROM, 0.1) and not H.on_ice(TO), "the chalk line starts on the ice and ends in the bank"
    C.tla((-1.1, 1.62, 0.05), 1.12, facing=20, aim_r=(20, 14, 0), aim_l=(40, 4, 0), tail=-46, head_tilt=3)
    Y.tail_out(-1, 1.3)
    H.scarf()
    h = H.world("tla-hand1")
    S.capsule("chalk-stick", h + Vector((-0.01, 0.0, 0.03)), h + Vector((0.02, -0.02, -0.09)), 0.016, CHALK)
    end = pts[-1]
    a = math.atan2(end.y - MID.y, end.x - MID.x) + math.pi / 2             # where the spiral would go on
    C.mac((1.86, 0.12, 0), 0.46, facing=-30, aim_r=(20, 30, 0), aim_l=(20, 30, 0), mood="happy")   # beside its trace, so that no figure hides a turn
    print("spiral ends at", [round(v, 2) for v in end], "heading", round(math.degrees(a)) % 360)
    for o in bpy.data.objects:
        if o.name.startswith(("spiral", "chalk")):
            o.display.show_shadows = False
    return ["spiral", "chalk-line"]


if __name__ == "__main__":
    S.W, S.H = 1200, 750
    os.makedirs(C.OUT, exist_ok=True)
    over = build()
    C.SKY = H.SKY
    bpy.context.scene.display.light_direction = Vector((-0.35, 0.3, 0.88)).normalized()
    C.shot(NAME, (0.1, -3.2, 2.7), (0.1, 0.56, 0.32), 33.5)
    seen = {k: v["part_seen"] for k, v in exact.layers(C.OUT, NAME, over, over, bare=over).items()}
    print(seen)
    assert seen["spiral"] > 0.85
    gap = exact.apart(C.OUT, NAME)
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump({"spirals": 1, "turns": TURNS, "lastRadiusM": R1, "chalkLines": 1, "partSeen": seen, "gapToTheFriends_px": gap, "size_px": [S.W, S.H]}, f, indent=1)
    print("ok:blockout", NAME)
