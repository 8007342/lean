"""Block-out for scene 1 of `np-complete-fast`: the two tables from near, one ball at each of three places.

    blender-python lean/art/tools/blockout_np_complete_fast_scene_1.py OUT_DIR

Two rules in a row are one rule: what reaches B also reaches C. Asserted: the chute from the wall falls to the round table, the new chute
falls from there to the second table; one ball in each of the two chutes and one on the round table.
"""
import json
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bpy  # noqa: E402
from mathutils import Vector  # noqa: E402
import blockout_classics as C  # noqa: E402
import blockout_np_complete_fast as H  # noqa: E402  (the hero: its room, chutes and tables)
import exact  # noqa: E402
import scene as S  # noqa: E402

NAME = "np-complete-fast-scene-1"
WHICH = 1                                                    # the one chute of the wall that is in this picture


def build():
    C.start(False)
    H.room()
    w, new = H.ways(), H.onward()
    H.check(w, new)
    over = H.tables([(WHICH, w[WHICH])], new, H.OAKS)
    balls = [H.ball("ball-first", w[WHICH][1][5]), H.ball("ball-table", H.around(LEAVE_SIDE, 0.12, H.BZ)), H.ball("ball-new", new[11])]
    assert len(balls) == 3
    S.box("crate", (1.68, -0.3, 0.16), (0.42, 0.4, 0.32), H.BEAM, bevel=0.012)
    C.mac((1.68, -0.3, 0.32), 0.56, facing=-52, aim_r=(84, -6, 0), aim_l=(20, 18, 0), mood="happy")
    over += H.lever("mac-hand_r", H.new_side(new, 14))
    H.quiet(over + balls)
    return over + balls, balls


LEAVE_SIDE = H.LEAVE + 20


if __name__ == "__main__":
    S.W, S.H = 1200, 750
    os.makedirs(C.OUT, exist_ok=True)
    over, balls = build()
    hands = [C.holding("mac", -1)]
    C.SKY = H.WALL
    bpy.context.scene.display.light_direction = Vector((-0.25, 0.25, 0.93)).normalized()
    C.shot(NAME, (0.75, -2.9, 1.7), (0.62, 0.2, 0.6), 38)
    things = [n for n in over if n.startswith("chute")] + ["onward", "round-top", "second-top"] + balls
    seen = {k: v["part_seen"] for k, v in exact.layers(C.OUT, NAME, things, over + hands, bare=over).items()}
    print(seen)
    assert min(seen[b] for b in balls) > 0.55 and seen["onward"] > 0.6
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump({"tables": 2, "chutesFromTheWall": 1, "chutesFromTheRoundTable": 1, "balls": 3, "partSeen": seen, "size_px": [S.W, S.H]}, f, indent=1)
    print("ok:blockout", NAME)
