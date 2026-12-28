"""Block-out for scene 1 of `ns-sobolev-six`: the same sand in three cups; only the middle one is full exactly to the rim.

    blender-python lean/art/tools/blockout_ns_sobolev_six_scene_1.py OUT_DIR

The cups are exponents: with 6, and with no other number, both sides of the inequality change by the same factor under a zoom. Asserted: the
volume of the sand is the same three times; in the first cup it stays below the rim, in the third it stands above it.
"""
import json
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bpy  # noqa: E402
from mathutils import Vector  # noqa: E402
import blockout_classics as C  # noqa: E402
import blockout_ns_space_slow as L  # noqa: E402  (its lathe)
import courtyard as Y  # noqa: E402
import exact  # noqa: E402
import scene as S  # noqa: E402

NAME = "ns-sobolev-six-scene-1"
TOP = 0.5
CUPS = [("wide", -0.52, 0.19, 0.24), ("middle", 0.0, 0.115, 0.29), ("low", 0.47, 0.15, 0.13)]      # place, radius, height of the rim
SANDV = math.pi * 0.115 ** 2 * 0.29                          # the middle cup holds exactly this much
SAND, SAND_L, PALE, GLASS, WALL, WALL_D, FLOOR, OAK_D, LAMP, SHADE = (0.93, 0.78, 0.46), (0.97, 0.86, 0.58), (0.86, 0.92, 0.93), (0.55, 0.74, 0.78), (0.36, 0.29, 0.25), (0.31, 0.25, 0.22), (0.3, 0.24, 0.2), (0.27, 0.18, 0.12), (1.0, 0.88, 0.55), (0.12, 0.42, 0.42)


def shed():
    S.box("floor", (0, 1, -0.02), (12, 9, 0.04), FLOOR, bevel=0)
    for k in range(-10, 11):
        S.box(f"plank{k}", (0.42 * k, 1.8, 1.5), (0.41, 0.06, 3.4), WALL if k % 2 else WALL_D, bevel=0.004)
    S.box("shelf", (0.95, 1.65, 1.42), (1.3, 0.24, 0.05), OAK_D, bevel=0.008)
    for k, x in enumerate((0.5, 0.82, 1.14, 1.42)):
        S.cyl(f"shelfpot{k}", (x, 1.62, 1.54), 0.1, 0.18, (0.62, 0.36, 0.24) if k % 2 else (0.7, 0.42, 0.28))
    S.capsule("lamp-cord", (0.0, 0.35, 3.2), (0.0, 0.35, 1.8), 0.008, OAK_D)
    bpy.ops.mesh.primitive_cone_add(vertices=40, radius1=0.24, radius2=0.05, depth=0.17, location=(0.0, 0.35, 1.76))
    S._finish(bpy.context.active_object, "lamp-shade", SHADE)
    S.sphere("lamp-bulb", (0.0, 0.35, 1.66), (0.07, 0.07, 0.07), LAMP)
    S.bench(TOP, (2.5, 0.9), y=0.0)


def cups():
    over, facts = [], {}
    y = -0.15
    for name, x, r, h in CUPS:
        z = TOP + 0.02
        L.lathe(f"cup-{name}", [(r, 0.0), (r, h)], PALE, (x, y, z), half=True)
        S.cyl(f"foot-{name}", (x, y, TOP + 0.01), r + 0.012, 0.02, GLASS, verts=64)
        C.torus(f"rim-{name}", (x, y, z + h), r, 0.007, GLASS)
        for s in (-1, 1):
            S.capsule(f"side-{name}{s}", (x + s * r, y, z), (x + s * r, y, z + h), 0.006, GLASS)
        q = r - 0.004
        level = min(h, SANDV / (math.pi * r * r))
        heap = 3 * max(0.0, SANDV - math.pi * r * r * h) / (math.pi * r * r)      # what does not fit stands as a cone above the rim
        S.cyl(f"sand-{name}", (x, y, z + level / 2), q, level, SAND, verts=64)
        S.cyl(f"sandtop-{name}", (x, y, z + level), q - 0.001, 0.003, SAND_L, verts=64)
        if heap > 1e-6:
            bpy.ops.mesh.primitive_cone_add(vertices=64, radius1=q, radius2=0.0, depth=heap, location=(x, y, z + h + heap / 2 + 0.002))
            S._finish(bpy.context.active_object, f"heap-{name}", SAND_L)
        assert abs(math.pi * r * r * (level + heap / 3) - SANDV) < 1e-9, "the same sand"
        facts[name] = round(level / h, 3) if heap <= 1e-6 else round(SANDV / (math.pi * r * r * h), 3)
        over += [o.name for o in bpy.data.objects if o.name.endswith((f"-{name}", f"-{name}-1", f"-{name}1"))]
    assert facts["wide"] < 0.6 and facts["middle"] == 1.0 and facts["low"] > 1.05, "too little, exactly full, too much"
    return over, facts


def build():
    C.start(False)
    shed()
    over, facts = cups()
    S.box("step", (-0.85, 1.2, 0.33), (1.5, 0.46, 0.66), OAK_D, bevel=0.012)
    C.tla((-0.85, 1.18, 0.66), 0.95, facing=8, aim_r=(20, 10, 0), aim_l=(20, 10, 0), tail=58)
    Y.tail_out(-1, 1.4)
    C.mac((0.96, -0.02, TOP), 0.5, facing=-30, aim_r=(20, 16, 0), aim_l=(20, 16, 0), mood="happy")
    for o in bpy.data.objects:
        if o.name in over or o.name.startswith(("shelf", "plank", "lamp")):
            o.display.show_shadows = False
    return over, [f"sand-{n}" for n, *_ in CUPS] + ["heap-low"], {"cups": 3, "sandOverRoomInTheCup": facts, "fullToTheRim": 1}


if __name__ == "__main__":
    S.W, S.H = 1200, 750
    os.makedirs(C.OUT, exist_ok=True)
    over, ask, facts = build()
    C.SKY = WALL_D
    bpy.context.scene.display.light_direction = Vector(((0.15, 0.25, 0.95))).normalized()
    C.shot(NAME, (0.12, -2.95, 1.6), (0.12, 0.1, 0.86), 38)
    seen = {k: v["part_seen"] for k, v in exact.layers(C.OUT, NAME, ask, over, bare=over).items()}
    print(seen)
    assert min(seen.values()) > 0.5
    gap = exact.apart(C.OUT, NAME)
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump({**facts, "partSeen": seen, "gapToTheFriends_px": gap, "size_px": [S.W, S.H]}, f, indent=1)
    print("ok:blockout", NAME)
