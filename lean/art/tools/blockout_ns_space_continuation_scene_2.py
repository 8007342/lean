"""Block-out for scene 2 of `ns-space-continuation`: a second and a third band, each higher, on a wall without a top in the picture.

    blender-python lean/art/tools/blockout_ns_space_continuation_scene_2.py OUT_DIR

Asserted: three bands, each higher than the one before; the water is below all of them; the wall leaves the picture at the top.
"""
import json
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bpy  # noqa: E402
from bpy_extras.object_utils import world_to_camera_view  # noqa: E402
from mathutils import Vector  # noqa: E402
import blockout_classics as C  # noqa: E402
import blockout_ns_space_continuation as H  # noqa: E402  (its colours and boots)
import courtyard as Y  # noqa: E402
import exact  # noqa: E402
import scene as S  # noqa: E402

NAME = "ns-space-continuation-scene-2"
WALL_Y, WATER, DECK, WALL_TOP = 0.75, 0.06, 0.2, 5.0
START, END = 0.36, 1.1                                       # where the bands begin; where the third one ends
BANDS, CHALK, MOSS = (0.36, 0.92, 1.5), (0.98, 0.97, 0.92), (0.5, 0.58, 0.46)


def wall():
    S.box("core", (0, WALL_Y + 0.12, WALL_TOP / 2 - 0.3), (9, 0.2, WALL_TOP + 0.6), H.WET, bevel=0)
    for j in range(17):
        for i in range(-7, 8):
            S.box(f"stone{i}_{j}", (0.62 * i + 0.31 * (j % 2), WALL_Y + 0.01, -0.12 + 0.3 * j + 0.15), (0.605, 0.05, 0.285), (H.STONE1, H.STONE2, H.STONE3)[(i + 2 * j) % 3], bevel=0.01)
    S.box("water", (0, -2, WATER - 0.02), (12, 5.5, 0.04), H.BLUE, bevel=0)
    for j, (x, z) in enumerate(((-1.9, 1.75), (1.75, 1.15), (0.9, 2.05))):       # ferns that grow in the joints
        for k in range(7):
            a = math.radians(200 + 23 * k)
            C.tube(f"fern{j}{k}", [(x, WALL_Y - 0.02, z), (x + 0.12 * math.cos(a), WALL_Y - 0.09, z + 0.05 + 0.06 * math.sin(a)), (x + 0.24 * math.cos(a), WALL_Y - 0.13, z - 0.08 + 0.12 * math.sin(a))], 0.014, H.TREE if k % 2 else H.TREE_D, [1, 0.8, 0.15])


def deck():
    for k in range(17):
        S.box(f"deck{k}", (-1.36 + 0.17 * k, 0.28, DECK - 0.02), (0.162, 0.8, 0.04), H.OAK if k % 2 else (0.55, 0.38, 0.23), bevel=0.006)
    for x in (-1.3, 0, 1.3):
        for y in (-0.06, 0.6):
            S.cyl(f"pile{x}{y}", (x, y, 0.02), 0.045, 0.34, H.OAK_D)


def bands(end):
    """The lowest is the painted red band; the second is drawn with chalk; the third is not finished and ends at the chalk.
    They begin right of both friends, so that no band runs behind a figure."""
    y = WALL_Y - 0.022
    names = []
    for k, z in enumerate(BANDS):
        x1 = 4.4 if k < 2 else end
        S.box(f"band{k}", ((START + x1) / 2, y, z), (x1 - START, 0.008, 0.075), H.RED if k == 0 else CHALK, bevel=0)
        names.append(f"band{k}")
    assert BANDS[0] < BANDS[1] < BANDS[2] and WATER < BANDS[0] - 0.1, "each band is higher, and the water is below all"
    return names


def build():
    C.start(False)
    wall()
    deck()
    C.tla((-0.92, 0.26, DECK), 1.08, facing=16, aim_r=(16, 12, 0), aim_l=(16, 12, 0), tail=-54, head_tilt=-8)
    Y.tail_out(1)
    H.boots()
    foot, tip = Vector((END + 0.06, 0.42, DECK)), Vector((END, WALL_Y - 0.035, BANDS[2]))      # the stick leans at the wall; no hand holds it
    over = bands(tip.x)
    S.capsule("chalk-holder", foot, foot.lerp(tip, 0.9), 0.013, H.OAK_D)
    S.capsule("chalk", foot.lerp(tip, 0.9), tip, 0.016, CHALK)
    C.mac((-0.06, 0.12, DECK), 0.56, facing=18, aim_r=(20, 16, 0), aim_l=(20, 16, 0), mood="curious")
    print("chalk", [round(v, 2) for v in tip])
    for o in bpy.data.objects:
        if o.name.startswith(("band", "chalk", "stone", "fern")):
            o.display.show_shadows = False
    return over + ["chalk-holder", "chalk"]


if __name__ == "__main__":
    S.W, S.H = 1200, 750
    os.makedirs(C.OUT, exist_ok=True)
    over = build()
    C.SKY = H.SKY
    bpy.context.scene.display.light_direction = Vector((0.25, 0.1, 0.96)).normalized()
    C.shot(NAME, (0.02, -3.2, 1.3), (0.02, 0.4, 0.98), 37)
    sc = bpy.context.scene
    assert world_to_camera_view(sc, sc.camera, Vector((0, WALL_Y, WALL_TOP))).y > 1.2, "the wall has no top in the picture"
    seen = {k: v["part_seen"] for k, v in exact.layers(C.OUT, NAME, over, over, bare=over).items()}
    print(seen)
    assert min(seen["chalk"], seen["chalk-holder"]) > 0.8, "nothing lies before the stick"
    gap = exact.apart(C.OUT, NAME)
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump({"bands": 3, "heightsM": BANDS, "waterM": WATER, "wallTop": "not in the picture", "partSeen": seen, "gapToTheFriends_px": gap, "size_px": [S.W, S.H]}, f, indent=1)
    print("ok:blockout", NAME)
