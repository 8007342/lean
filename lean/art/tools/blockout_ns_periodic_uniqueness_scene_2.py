"""Block-out for scene 2 of `ns-periodic-uniqueness`: an empty jar under a closed tap, and a second empty jar to compare.

    blender-python lean/art/tools/blockout_ns_periodic_uniqueness_scene_2.py OUT_DIR

Asserted: two equal jars with nothing in them; one tap, with nothing between its mouth and the jar.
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
import blockout_ns_space_slow as L  # noqa: E402  (its lathe)
import courtyard as yard  # noqa: E402
import exact  # noqa: E402
import scene as S  # noqa: E402

NAME = "ns-periodic-uniqueness-scene-2"
S.W, S.H = 1200, 750
TOP, R, HIGH = 0.45, 0.17, 0.42                              # table; both jars: radius and height
JAR = Vector((0.32, -0.05, TOP + 0.004))
INSIDE, GLASS, BOTTOM, BRASS, BRASS_D, OAK, LIGHT = (0.88, 0.94, 0.95), (0.6, 0.75, 0.8), (0.75, 0.86, 0.89), (0.84, 0.65, 0.28), (0.64, 0.47, 0.18), (0.6, 0.42, 0.26), (0.95, 0.95, 0.88)


def jar(n, at):
    L.lathe(f"{n}-wall", [(R, 0.0), (R, HIGH - 0.05), (R - 0.025, HIGH)], INSIDE, at, half=True)
    S.cyl(f"{n}-bottom", at + Vector((0, 0, 0.007)), R, 0.014, BOTTOM, verts=64)
    C.torus(f"{n}-foot", at + Vector((0, 0, 0.007)), R, 0.007, GLASS)
    C.torus(f"{n}-lip", at + Vector((0, 0, HIGH)), R - 0.022, 0.01, GLASS)
    for s in (-1, 1):
        S.capsule(f"{n}-edge{s}", at + Vector((s * R, 0, 0)), at + Vector((s * R, 0, HIGH - 0.05)), 0.006, GLASS)
        S.capsule(f"{n}-neck{s}", at + Vector((s * R, 0, HIGH - 0.05)), at + Vector((s * (R - 0.022), 0, HIGH)), 0.006, GLASS)
    return [f"{n}-{k}" for k in ("wall", "bottom", "foot", "lip", "edge-1", "edge1", "neck-1", "neck1")]


def tap():
    x, y, z = JAR.x, JAR.y, TOP + 0.86
    S.capsule("t-pipe", (x, 0.55, 0.0), (x, 0.55, z), 0.03, BRASS_D)            # the pipe comes up behind the table
    S.capsule("t-arm", (x, 0.55, z), (x, y, z), 0.028, BRASS)
    S.capsule("t-mouth", (x, y, z), (x, y, z - 0.12), 0.026, BRASS)
    C.torus("t-ring", (x, y, z - 0.14), 0.027, 0.008, BRASS_D)
    S.capsule("t-stem", (x, 0.2, z), (x, 0.2, z + 0.08), 0.012, BRASS_D)
    S.capsule("t-handle", (x - 0.09, 0.2, z + 0.09), (x + 0.09, 0.2, z + 0.09), 0.014, BRASS)      # across the pipe: turned off
    return ["t-pipe", "t-arm", "t-mouth", "t-ring", "t-stem", "t-handle"], z - 0.15


def world(name):
    bpy.context.view_layer.update()
    return bpy.data.objects[name].matrix_world.translation.copy()


def build():
    C.start(False)
    P.EVENING = LIGHT
    P.room()
    for o in list(bpy.data.objects):
        if o.name.startswith(("floorpot", "basket")):
            bpy.data.objects.remove(o, do_unlink=True)
    S.bench(TOP, (2.6, 0.9), y=0.0)
    over, mouth = tap()
    over += jar("one", JAR)
    C.tla((-1.6, 1.2, 0), 0.92, facing=20, aim_r=(20, 12, 0), aim_l=(20, 12, 0), tail=60)      # beside the jars, not behind them
    yard.tail_out(-1)
    two = Vector((-0.595, 0.1, TOP + 0.004))                 # on the table; no hand holds it
    over += jar("two", two)
    C.mac((0.88, -0.12, TOP), 0.52, facing=-40, aim_r=(62, 40, 0), aim_l=(62, 40, 0), mood="curious")
    print("second jar", [round(v, 2) for v in two])
    for o in bpy.data.objects:
        if o.name.startswith(("one-", "two-", "t-", "shelf", "potleaf")):
            o.display.show_shadows = False
    # nothing in the jars, and nothing between the tap and the jar
    bpy.context.view_layer.update()
    deps = bpy.context.evaluated_depsgraph_get()
    hit = bpy.context.scene.ray_cast(deps, Vector((JAR.x, JAR.y, mouth - 0.02)), Vector((0, 0, -1)))
    assert hit[0] and hit[4].name == "one-bottom", f"free from the tap down to the bottom of the jar: {hit[4]}"
    hit = bpy.context.scene.ray_cast(deps, two + Vector((0, 0, HIGH - 0.02)), Vector((0, 0, -1)))
    assert hit[0] and hit[4].name == "two-bottom", "the second jar is empty too"
    return over


if __name__ == "__main__":
    os.makedirs(C.OUT, exist_ok=True)
    over = build()
    C.SKY = LIGHT
    bpy.context.scene.display.light_direction = Vector((0.1, 0.15, 0.98)).normalized()
    C.shot(NAME, (-0.23, -2.85, 1.5), (-0.23, 0.1, 0.86), 38)
    seen = {k: v["part_seen"] for k, v in exact.layers(C.OUT, NAME, ["one-wall", "two-wall", "t-mouth", "t-handle"], over, bare=over).items()}
    print(seen)
    gap = exact.apart(C.OUT, NAME)
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump({"jars": 2, "emptyJars": 2, "taps": 1, "drops": 0, "partSeen": seen, "gapToTheFriends_px": gap, "size_px": [S.W, S.H]}, f, indent=1)
    print("ok:blockout", NAME)
