"""Block-out for the new hero of the CentiLEAN page: both friends on the same side of a chessboard, and on the other side only white fog.

Board and pieces are those of scene-1, seen from the side and without the cards. The fog is a part of the exact layer: a slow change from clear to white,
without a line or a shape. Asserted: only the pieces of one side are on the board, and both friends are on that side.

    blender-python lean/art/tools/blockout_centilean_hero.py OUT_DIR [--draft]
"""
import json
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import bpy  # noqa: E402
from mathutils import Vector  # noqa: E402
import blockout_classics as C  # noqa: E402
import courtyard as Y  # noqa: E402
import numpy as np  # noqa: E402
import blockout_centilean_scene_1 as B  # noqa: E402
import exact  # noqa: E402
import hero  # noqa: E402
import scene as S  # noqa: E402

NAME, FOG, START = "centilean", (0.965, 0.970, 0.975), 0.60   # the fog begins at this part of the width


def build():
    got = B.build()
    for o in list(bpy.data.objects):
        if o.name.startswith(("card", "fog", "tla", "mac")):
            bpy.data.objects.remove(o, do_unlink=True)
    S.box("wall", (0, 4.4, 1.5), (40, 0.1, 5), (0.62, 0.74, 0.60), bevel=0)
    for i in range(-6, 7):
        S.sphere(f"bush{i}", (1.0 * i, 3.7 + 0.2 * (i % 2), 0.45), (0.75, 0.4, 0.75), (0.46, 0.62, 0.42) if i % 2 else (0.52, 0.68, 0.47))
    C.tla((-1.62, 0.34, 0), 1.12, facing=46)
    Y.tail_out(-1)
    Y.look_down(-8)
    C.mac((-0.92, -0.42, B.TOP), 0.44, facing=52, aim_r=(20, 14, 0), aim_l=(20, 14, 0), mood="curious")
    pieces = [n for n in got["every"] if n.startswith("piece")]
    assert len(B.check_moves()) == 16 == len([n for n in pieces if "-" not in n]) and all(r <= 1 for _, r in B.check_moves()), "sixteen pieces, all on their side"
    assert all(Y.world(f"{w}-root").x < B.CX - 4 * B.U for w in ("tla", "mac")), "both friends sit on that side too"
    over = [n for n in got["over"] if not n.startswith("card")]
    return {"gap": 40, "every": pieces, "over": over, "bare": over, "least": {n: 0.0 for n in pieces},
            "out": {"squares": 64, "pieces": 16, "opposite": 0, "fogBeginsAtPx": round(START * S.W)}}


def lay_fog():
    """The fog lies over everything on the right: over the picture, and in the overlay with its own thickness."""
    path = lambda k: os.path.join(C.OUT, f"{NAME}{k}.png")
    base, over = exact._pixels(path("")), exact._pixels(path("-overlay"))
    t = np.clip(((np.arange(S.W) + 0.5) / S.W - START) / (0.96 - START), 0, 1)
    f = t ** 3 * (t * (6 * t - 15) + 10)
    assert np.all(np.diff(f) >= 0) and np.abs(np.diff(f)).max() < 0.008, "it only gets thicker, and slowly"
    f = np.broadcast_to(f[None, :, None], (S.H, S.W, 1))
    white, m = np.array(FOG, dtype=np.float32), over[..., 3:]
    alpha = f + m * (1 - f)
    exact._save(path(""), np.concatenate([base[..., :3] * (1 - f) + white * f, np.ones_like(m)], 2))
    exact._save(path("-overlay"), np.concatenate([np.where(alpha > 0, (white * f + over[..., :3] * m * (1 - f)) / np.maximum(alpha, 1e-6), 0), alpha], 2))
    exact._save(path("-mask"), np.concatenate([alpha] * 3 + [np.ones_like(m)], 2))


if __name__ == "__main__":
    C.SKY = (0.93, 0.95, 0.96)
    hero.run(NAME, build, ((-0.42, -3.75, 1.85), (-0.42, 0.10, 0.72), 35, False), (-0.4, -0.4, 0.85))
    lay_fog()
