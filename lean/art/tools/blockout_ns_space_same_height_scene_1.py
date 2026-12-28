"""Block-out for scene 1 of `ns-space-same-height`: one ring of the pillar lies on the bench beside a flat round basin.

    blender-python lean/art/tools/blockout_ns_space_same_height_scene_1.py OUT_DIR

One height tells everything: the flow does not depend on it. Asserted: the whirl in the ring on the bench, in the basin and in every ring of
the pillar has the same shape and size.
"""
import json
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bpy  # noqa: E402
from mathutils import Vector  # noqa: E402
import blockout_classics as C  # noqa: E402
import blockout_ns_space_same_height as H  # noqa: E402  (the hero: its yard and pillar)
import courtyard as Y  # noqa: E402
import exact  # noqa: E402
import scene as S  # noqa: E402

NAME = "ns-space-same-height-scene-1"
K, BENCH, RING, BASIN = 0.74, 0.34, Vector((-0.2, -0.22, 0)), Vector((0.5, -0.22, 0))       # size against the hero; height of the bench; two places


def shape(prefix):
    """Points of the two dye arms, seen from the middle of their plate."""
    out = []
    for arm in (0, 1):
        o = bpy.data.objects[f"{prefix}{arm}"]
        ev = o.evaluated_get(bpy.context.evaluated_depsgraph_get())
        out += [ev.matrix_world @ v.co for v in ev.to_mesh().vertices]
        ev.to_mesh_clear()
    return out


def rings(at, foot, count, prefix):
    before = {o.name for o in bpy.data.objects}
    H.AT, H.FOOT, H.RINGS = at, foot, count
    H.pillar()
    names = []
    for o in [o for o in bpy.data.objects if o.name not in before]:
        o.name = prefix + o.name.split(".")[0]
        names.append(o.name)
    return names


def build():
    C.start(False)
    H.yard()
    big = H.whirl
    H.whirl = lambda t, arm: tuple(K * v for v in big(t, arm))
    H.R, H.STEP = H.R * K, H.STEP * K
    one = rings(RING, BENCH, 1, "one-")
    for n in ("one-foot", "one-foot-low"):
        bpy.data.objects.remove(bpy.data.objects[n], do_unlink=True)
        one.remove(n)
    C.torus("one-top", RING + Vector((0, 0, BENCH + H.STEP)), H.R + 0.004, 0.011, H.GLASS)
    tall = rings(Vector((0.16, 1.3, 0)), 0.42, 11, "tall-")
    # the basin of the plane theorems: flat, round, the same whirl
    S.cyl("basin", BASIN + Vector((0, 0, BENCH + 0.04)), H.R + 0.05, 0.08, H.STONE, verts=64)
    S.cyl("basin-water", BASIN + Vector((0, 0, BENCH + 0.081)), H.R, 0.006, H.FLOORW, verts=64)
    C.torus("basin-rim", BASIN + Vector((0, 0, BENCH + 0.08)), H.R + 0.025, 0.026, H.STONE_D)
    for arm in (0, 1):
        pts = [BASIN + Vector((*H.whirl(i / 40, arm), BENCH + 0.094)) for i in range(41)]
        C.tube(f"basin-dye{arm}", pts, 0.02, H.DYE if arm else H.DYE_D, [1 - 0.8 * i / 40 for i in range(41)])
    bpy.context.view_layer.update()
    ref = [p - RING for p in shape("one-dye0")]
    for q, at in [(shape("basin-dye"), BASIN)] + [(shape(f"tall-dye{k}"), Vector((0.16, 1.3, 0))) for k in range(11)]:
        assert len(q) == len(ref) and max(math.hypot((p - at).x - r.x, (p - at).y - r.y) for p, r in zip(q, ref)) < 1e-4, "the same whirl everywhere"
    S.box("bench", (0.32, -0.2, BENCH - 0.04), (1.95, 0.86, 0.08), H.STONE_D, bevel=0.014)
    for x in (-0.45, 1.1):
        S.box(f"bench-leg{x}", (x, -0.2, (BENCH - 0.08) / 2), (0.16, 0.7, BENCH - 0.08), H.STONE, bevel=0.012)
    C.tla((-1.34, 0.85, 0), 1.06, facing=16, aim_r=(20, 10, 0), aim_l=(20, 10, 0), tail=-58)
    Y.tail_out(-1, 1.4)
    body = bpy.data.objects["tla-body"]
    bpy.ops.mesh.primitive_cone_add(vertices=48, radius1=0.3, radius2=0.14, depth=0.46)
    o = S._finish(bpy.context.active_object, "tla-cape", H.CAPE)
    o.parent, o.location, o.scale = body, (0, 0.0, 0.51), (1, 0.88, 1)
    o = C.torus("tla-hood", (0, 0.03, 0.74), 0.17, 0.055, H.CAPE_D, rot=(-8, 0, 0))
    o.parent = body
    C.mac((1.19, -0.1, BENCH), 0.5, facing=-34, aim_r=(20, 16, 0), aim_l=(20, 16, 0), mood="curious")
    over = one + ["one-top"] + tall + ["basin", "basin-water", "basin-rim", "basin-dye0", "basin-dye1"]
    for o in bpy.data.objects:
        if o.name in over or o.name.startswith(("wall", "leaf", "tree")):
            o.display.show_shadows = False
    return over, ["one-dye00", "one-dye01", "basin-dye0", "basin-dye1"], {"ringsOnTheBench": 1, "pillars": 1, "basins": 1}


if __name__ == "__main__":
    S.W, S.H = 1200, 750
    os.makedirs(C.OUT, exist_ok=True)
    over, ask, facts = build()
    C.SKY = H.RAIN
    bpy.context.scene.display.light_direction = Vector(((0.15, 0.15, 0.97))).normalized()
    C.shot(NAME, (0.0, -3.1, 1.95), (0.0, 0.25, 0.8), 34.5)
    seen = {k: v["part_seen"] for k, v in exact.layers(C.OUT, NAME, ask, over, bare=over).items()}
    print(seen)
    assert min(seen.values()) > 0.6
    gap = exact.apart(C.OUT, NAME)
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump({**facts, "partSeen": seen, "gapToTheFriends_px": gap, "size_px": [S.W, S.H]}, f, indent=1)
    print("ok:blockout", NAME)
