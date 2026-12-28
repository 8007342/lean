"""Block-out for scene 1 of `ns-space-certificate`: three hoops on the tiles, from narrow to wide, beside the trough.

    blender-python lean/art/tools/blockout_ns_space_certificate_scene_1.py OUT_DIR

The hoops are the bound at three times, the trough is the limit. The trough runs away from the viewer, so that its width can be compared
with the hoops. Asserted: three sizes in order; the widest is clearly narrower than the inside of the trough.
"""
import json
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bpy  # noqa: E402
from mathutils import Vector  # noqa: E402
import blockout_classics as C  # noqa: E402
import blockout_ns_space_certificate as H  # noqa: E402  (the hero: its terrace, tiles and colours)
import courtyard as Y  # noqa: E402
import exact  # noqa: E402
import scene as S  # noqa: E402

NAME = "ns-space-certificate-scene-1"
HOOPS, GAP, FRONT = (0.13, 0.21, 0.32), 0.13, -0.35          # radii; the gap between two hoops; the front of the trough
TX, HALF, WALL, RIM, WATER = 1.12, 0.45, 0.1, 0.4, 0.31      # trough: middle, half of the inner width, wall, height, water


def trough():
    y1 = 2.3
    mid, ln = (FRONT + y1) / 2, y1 - FRONT
    for s in (-1, 1):
        S.box(f"wall{s}", (TX + s * (HALF + WALL / 2), mid, RIM / 2), (WALL, ln, RIM), H.STONE_D, bevel=0.008)
        S.box(f"rim{s}", (TX + s * (HALF + WALL / 2), mid, RIM + 0.012), (WALL + 0.03, ln + 0.02, 0.03), H.STONE, bevel=0.01)
    S.box("wall-front", (TX, FRONT + WALL / 2, RIM / 2), (2 * (HALF + WALL), WALL, RIM), H.STONE_D, bevel=0.008)
    S.box("rim-front", (TX, FRONT + WALL / 2, RIM + 0.013), (2 * (HALF + WALL) + 0.03, WALL + 0.03, 0.03), H.STONE, bevel=0.01)
    S.box("water", (TX, mid, WATER - 0.02), (2 * HALF, ln, 0.04), H.WATER_C, bevel=0)
    for j in range(3):                                       # square tiles in front and on the side
        for i in range(8):
            S.box(f"tile{i}_{j}", (TX - HALF - WALL + 0.0688 + 0.1375 * i, FRONT - 0.004, 0.066 + 0.134 * j), (0.129, 0.012, 0.126), H.TILE if (i + j) % 2 else H.TILE_D, bevel=0.004)
        for i in range(19):
            S.box(f"stile{i}_{j}", (TX - HALF - WALL - 0.004, FRONT + 0.07 + 0.1375 * i, 0.066 + 0.134 * j), (0.012, 0.129, 0.126), H.TILE if (i + j) % 2 else H.TILE_D, bevel=0.004)


def lamp(x, y, z):
    """The brass lamp of the hero; here it stands on the parapet."""
    bpy.ops.mesh.primitive_cone_add(vertices=40, radius1=0.12, radius2=0.035, depth=0.08, location=(x, y, z + 0.215))
    S._finish(bpy.context.active_object, "lamp-hat", H.BRASS)
    S.cyl("lamp-glass", (x, y, z + 0.1), 0.08, 0.15, H.GLOW)
    S.sphere("lamp-flame", (x, y - 0.075, z + 0.095), (0.02, 0.01, 0.042), H.FLAME)
    S.cyl("lamp-foot", (x, y, z + 0.013), 0.1, 0.028, H.BRASS)
    C.torus("lamp-ring", (x, y, z + 0.29), 0.035, 0.006, H.BRASS, rot=(90, 0, 0))


def build():
    C.start(False)
    H.terrace()
    for o in list(bpy.data.objects):
        if o.name.startswith(("pot2", "leaf2")):
            bpy.data.objects.remove(o, do_unlink=True)
    trough()
    lamp(0.55, 2.6, 0.91)
    x = TX - HALF - WALL - 0.2                               # from the trough to the left: wide, middle, narrow
    over = []
    places = []
    for k, r in reversed(list(enumerate(HOOPS))):
        x -= r
        C.torus(f"hoop{k}", (x, FRONT + 0.32, 0.013), r, 0.011, H.BRASS)
        over.append(f"hoop{k}")
        places.append(round(x, 3))
        x -= r + GAP
    C.tla((-0.62, 0.82, 0), 1.25, facing=14, aim_r=(20, 12, 0), aim_l=(52, 10, 0), tail=40, head_tilt=4)
    Y.tail_out(-1, 1.4)
    body = bpy.data.objects["tla-body"]
    bpy.ops.mesh.primitive_cone_add(vertices=48, radius1=0.285, radius2=0.12, depth=0.24)
    o = S._finish(bpy.context.active_object, "tla-shawl", H.SHAWL)
    o.parent, o.location, o.scale = body, (0, -0.01, 0.62), (1, 0.86, 1)
    C.mac((TX - HALF - WALL / 2, FRONT + 0.75, RIM + 0.027), 0.5, facing=-38, aim_r=(46, 8, 0), aim_l=(20, 16, 0), mood="curious")
    for o in bpy.data.objects:
        if o.name.startswith(("leaf", "hill", "lamp", "hoop")):
            o.display.show_shadows = False
    print("hoops at", places)
    assert HOOPS[0] * 1.3 < HOOPS[1] and HOOPS[1] * 1.3 < HOOPS[2], "in order of size"
    assert HOOPS[2] < 0.8 * HALF, "the widest is narrower than the trough"
    return over


if __name__ == "__main__":
    S.W, S.H = 1200, 750
    os.makedirs(C.OUT, exist_ok=True)
    over = build()
    C.SKY = H.NIGHT
    bpy.context.scene.display.light_direction = Vector((0.2, 0.3, 0.93)).normalized()
    C.shot(NAME, (0.24, -3.1, 1.95), (0.24, 0.3, 0.58), 37)
    seen = {k: v["part_seen"] for k, v in exact.layers(C.OUT, NAME, sorted(over), over, bare=over).items()}
    print(seen)
    assert min(seen.values()) > 0.9
    gap = exact.apart(C.OUT, NAME)
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump({"hoops": 3, "hoopRadiiM": HOOPS, "troughHalfWidthM": HALF, "partSeen": seen, "gapToTheFriends_px": gap, "size_px": [S.W, S.H]}, f, indent=1)
    print("ok:blockout", NAME)
