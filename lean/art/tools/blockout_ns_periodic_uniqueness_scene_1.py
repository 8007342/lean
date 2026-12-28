"""Block-out for scene 1 of `ns-periodic-uniqueness`: two boards with the same groove leave one single line on the paper between them.

    blender-python lean/art/tools/blockout_ns_periodic_uniqueness_scene_1.py OUT_DIR

The upper board stands open like the cover of a book, on its back edge. Asserted: closed again, its groove falls on the line at every place.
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
import courtyard as yard  # noqa: E402
import exact  # noqa: E402
import scene as S  # noqa: E402

NAME = "ns-periodic-uniqueness-scene-1"
S.W, S.H = 1200, 750
TOP, W, D, HINGE, OPEN = 0.42, 1.0, 0.5, 0.2, math.radians(98)     # table; a board: width, depth; its back edge; how far the upper one is open
BOARD, BOARD_D, GROOVE, PAPER, LINE, START, LIGHT = (0.9, 0.76, 0.54), (0.78, 0.62, 0.4), (0.4, 0.26, 0.15), (0.97, 0.97, 0.94), (0.16, 0.42, 0.42), (0.95, 0.77, 0.2), (0.95, 0.95, 0.88)


def groove(t):
    """Place on a board: along its width, and the distance from the hinge."""
    return -0.36 + 0.72 * t, 0.25 + 0.12 * math.sin(2 * math.pi * 1.15 * t + 0.4)


def boards():
    z = TOP + 0.05
    S.box("low", (0, HINGE - D / 2, TOP + 0.025), (W, D, 0.05), BOARD, bevel=0.006)
    S.box("paper", (0, HINGE - D / 2, z + 0.003), (W - 0.1, D - 0.06, 0.004), PAPER, bevel=0)
    flat = [(x, HINGE - d, z + 0.007) for x, d in [groove(i / 80) for i in range(81)]]
    C.tube("line", flat, 0.006, LINE)
    hinge = Vector((0, HINGE + 0.012, z + 0.006))
    up = lambda d, off=0.0: hinge + Vector((0, -d * math.cos(OPEN) - off * math.sin(OPEN), d * math.sin(OPEN) - off * math.cos(OPEN)))
    # up(d, off): the point at the distance d from the hinge, off in front of the inner face
    o = S.box("high", up(D / 2, -0.025), (W, D, 0.05), BOARD, bevel=0.006)
    o.rotation_euler = (-OPEN, 0, 0)
    on = [up(d, 0.002) + Vector((x, 0, 0)) for x, d in [groove(i / 80) for i in range(81)]]
    C.tube("groove", on, 0.017, GROOVE)
    x, d = groove(0)
    S.cyl("start", up(d, 0.02) + Vector((x, 0, 0)), 0.03, 0.006, START).rotation_euler = (math.pi / 2 - (OPEN - math.pi / 2), 0, 0)
    for i in range(81):                                      # close the board: turn it back about the hinge
        p = on[i] - hinge
        back = math.hypot(p.y, p.z)
        assert abs(p.x - flat[i][0]) < 1e-6 and abs(math.sqrt(max(back ** 2 - 0.002 ** 2, 0)) - (HINGE - flat[i][1])) < 1e-6, "the groove falls on the line"
    return ["low", "paper", "line", "high", "groove", "start"], up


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
    S.bench(TOP, (2.6, 1.0), y=-0.02)
    over, up = boards()
    C.tla((-1.3, 0.72, 0), 1.04, facing=16, aim_r=(20, 12, 0), aim_l=(20, 12, 0), tail=60)      # beside the boards, not behind them
    yard.tail_out(-1)
    head = bpy.data.objects["tla-head"]
    S.capsule("tla-pencil", (0.3, -0.18, 0.12), (0.42, -0.02, 0.2), 0.014, START).parent = head
    C.mac((0.86, -0.12, TOP), 0.52, facing=-46, aim_r=(100, 0, 0), aim_l=(24, 20, 0), mood="curious")
    print("hands", [round(v, 2) for v in world("tla-hand1")], [round(v, 2) for v in world("mac-hand_r")], "corner", [round(v, 2) for v in up(D)])
    for o in bpy.data.objects:
        if o.name.startswith(("line", "groove", "paper", "start", "shelf", "leaf")):
            o.display.show_shadows = False
    return over


if __name__ == "__main__":
    os.makedirs(C.OUT, exist_ok=True)
    over = build()
    C.SKY = LIGHT
    bpy.context.scene.display.light_direction = Vector((0.1, 0.15, 0.98)).normalized()
    C.shot(NAME, (-0.2, -2.75, 1.85), (-0.2, 0.1, 0.76), 38)
    seen = {k: v["part_seen"] for k, v in exact.layers(C.OUT, NAME, over, over, bare=over).items()}
    print(seen)
    assert min(seen["line"], seen["groove"]) > 0.85          # the line is a round cord, half sunk into the paper
    gap = exact.apart(C.OUT, NAME)
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump({"boards": 2, "sheets": 1, "linesOnThePaper": 1, "partSeen": seen, "gapToTheFriends_px": gap, "size_px": [S.W, S.H]}, f, indent=1)
    print("ok:blockout", NAME)
