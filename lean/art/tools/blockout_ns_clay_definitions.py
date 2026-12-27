"""Block-out for the hero of `ns-clay-definitions`: a box with four equal compartments and the same arrow in each.

    blender-python lean/art/tools/blockout_ns_clay_definitions.py OUT_DIR

A flow that repeats is the same in every box. Asserted: four compartments of one size; one arrow mesh, used four times, at the same place in
each compartment, without a turn or a change of size.
"""
import json
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bpy  # noqa: E402
from mathutils import Vector  # noqa: E402
import blockout_classics as C  # noqa: E402
import blockout_ns_clay_definitions_scene_1 as H  # noqa: E402  (scene 1: its workshop and colours)
import exact  # noqa: E402
import scene as S  # noqa: E402

NAME = "ns-clay-definitions"
S.W, S.H = 1600, 1000
SIDE, BAR, DEEP, MID = 0.4, 0.034, 0.26, Vector((0.02, 0.02, 0))      # inside of a compartment, thickness of the wood, depth, place


def arrow_mesh():
    u = Vector((math.cos(math.radians(24)), 0, math.sin(math.radians(24))))
    v = Vector((-u.z, 0, u.x))
    g = [(-0.13, -0.022), (0.03, -0.022), (0.03, -0.06), (0.13, 0), (0.03, 0.06), (0.03, 0.022), (-0.13, 0.022)]
    front = [u * a + v * b + Vector((0, -0.014, 0)) for a, b in g]
    back = [p + Vector((0, 0.028, 0)) for p in front]
    n = len(g)
    me = bpy.data.meshes.new("arrow")
    me.from_pydata(front + back, [], [tuple(range(n)), tuple(range(2 * n - 1, n - 1, -1))] + [(i, n + i, n + (i + 1) % n, (i + 1) % n) for i in range(n)])
    me.materials.append(S.mat(H.TEAL))
    return me


def build():
    C.start(False)
    H.workshop()
    step, z0 = SIDE + BAR, H.TOP + BAR
    over, middles = [], []
    for i in range(2):
        for j in range(2):
            c = Vector((MID.x + (i - 0.5) * step, MID.y, z0 + SIDE / 2 + j * step))
            S.box(f"box-back{i}{j}", c + Vector((0, DEEP / 2, 0)), (SIDE, 0.012, SIDE), H.BACK, bevel=0)
            middles.append(c)
    for k in range(3):
        S.box(f"box-v{k}", (MID.x + (k - 1) * step, MID.y, z0 + step - BAR / 2), (BAR, DEEP, 2 * step + BAR), H.PINE, bevel=0.004)
        S.box(f"box-h{k}", (MID.x, MID.y, z0 - BAR / 2 + k * step), (2 * step + BAR - 0.002, DEEP - 0.002, BAR), H.PINE, bevel=0.004)
    me = arrow_mesh()
    for n, c in enumerate(middles):
        o = bpy.data.objects.new(f"arrow{n}", me)
        bpy.context.scene.collection.objects.link(o)
        o.location = c + Vector((0, DEEP / 2 - 0.03, 0))
    bpy.context.view_layer.update()
    arrows = [bpy.data.objects[f"arrow{n}"] for n in range(4)]
    off = [a.matrix_world.translation - c for a, c in zip(arrows, middles)]
    assert len({a.data.name for a in arrows}) == 1 and all((p - off[0]).length < 1e-6 for p in off), "the same arrow at the same place in each"
    assert all(tuple(a.scale) == (1, 1, 1) and tuple(a.rotation_euler) == (0, 0, 0) for a in arrows), "same length, same direction"
    over = [o.name for o in bpy.data.objects if o.name.startswith(("box", "arrow"))]
    C.tla((-1.0, 0.44, 0), 1.36, facing=20, aim_r=(20, 10, 0), aim_l=(20, 10, 0), tail=-46)
    bpy.context.view_layer.update()
    C.mac((0.98, -0.08, H.TOP), 0.56, facing=-30, aim_r=(20, 16, 0), aim_l=(20, 16, 0), mood="happy")
    for o in bpy.data.objects:
        if o.name in over or o.name.startswith(("wtile", "jug", "shelf")):
            o.display.show_shadows = False
    return over, [f"arrow{n}" for n in range(4)], {"compartments": 4, "arrows": 4, "sideOfACompartmentM": SIDE}


if __name__ == "__main__":
    os.makedirs(C.OUT, exist_ok=True)
    over, ask, facts = build()
    C.SKY = H.WALL
    bpy.context.scene.display.light_direction = Vector(((0.2, 0.2, 0.96))).normalized()
    C.shot(NAME, (0.0, -3.35, 1.45), (0.0, 0.05, 0.93), 36)
    seen = {k: v["part_seen"] for k, v in exact.layers(C.OUT, NAME, ask, over, bare=over).items()}
    print(seen)
    assert min(seen.values()) > 0.95
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump({**facts, "partSeen": seen, "size_px": [S.W, S.H]}, f, indent=1)
    print("ok:blockout", NAME)
