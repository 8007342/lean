"""Block-out for scene-1 of `centilean`: the moves are planned, and each still has to be played.

A chessboard from above. Both friends are on the left, on the side of the white pieces, and nobody is on the right. All white pieces stand on their first squares. Three plain
cards lie on e4, f3 and c4: a pawn, a knight and a bishop can go there, one after the other. The program tries these three moves.

    blender-python lean/art/tools/blockout_centilean_scene_1.py OUT_DIR [--draft]
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import bpy  # noqa: E402,F401  (before mathutils)
from mathutils import Vector  # noqa: E402
import blockout_classics as C  # noqa: E402
import courtyard as Y  # noqa: E402
import hero  # noqa: E402
import scene as S  # noqa: E402


NAME, U, CX, CY, TOP = "centilean-scene-1", 0.158, 0.12, -0.02, 0.60
LIGHT, DARK, PIECE, WOOD, CARD = (0.93, 0.86, 0.72), (0.52, 0.37, 0.25), (0.98, 0.95, 0.88), (0.62, 0.45, 0.30), (0.42, 0.66, 0.62)
BACK = "RNBQKBNR"
PLAN = [((4, 1), (4, 3)), ((6, 0), (5, 2)), ((5, 0), (2, 3))]          # (file, rank) from 0: e2-e4, g1-f3, f1-c4
SHAPE = {"P": [(0, 0), (.040, 0), (.040, .012), (.018, .030), (.014, .060), (.026, .066), (.028, .085), (.018, .102), (0, .106)],
         "R": [(0, 0), (.046, 0), (.046, .014), (.028, .034), (.026, .085), (.040, .092), (.040, .122), (.022, .122), (.022, .108), (0, .108)],
         "B": [(0, 0), (.046, 0), (.046, .014), (.022, .036), (.016, .090), (.030, .096), (.030, .120), (.012, .150), (.010, .162), (0, .166)],
         "Q": [(0, 0), (.050, 0), (.050, .016), (.026, .040), (.018, .120), (.040, .160), (.030, .164), (.014, .176), (0, .182)],
         "K": [(0, 0), (.052, 0), (.052, .016), (.028, .042), (.020, .130), (.038, .150), (.038, .178), (.016, .190), (.016, .212), (0, .218)],
         "N": [(0, 0), (.046, 0), (.046, .014), (.028, .034), (.024, .050), (0, .050)]}


def check_moves():
    board = {(f, 0): k for f, k in enumerate(BACK)} | {(f, 1): "P" for f in range(8)}
    start = dict(board)
    for (a, b), (c, d) in PLAN:
        k, dx, dy = board.pop((a, b)), c - a, d - b
        assert (c, d) not in board
        if k == "P":
            assert dx == 0 and dy == 2 and b == 1 and (a, 2) not in board
        elif k == "N":
            assert sorted((abs(dx), abs(dy))) == [1, 2]
        else:
            assert k == "B" and abs(dx) == abs(dy) and not any((a + i * dx // abs(dx), b + i * dy // abs(dy)) in board for i in range(1, abs(dx)))
        board[(c, d)] = k
    return start


def at(f, r, z=0.0):
    """They look to the right: rank 1 is on the left, and the file a is far away."""
    return Vector((CX + (r - 3.5) * U, CY + (3.5 - f) * U, TOP + 0.03 + z))


def build():
    start = check_moves()
    C.start(False)
    S.box("terrace", (0, 2, -0.05), (30, 20, 0.1), (0.84, 0.82, 0.78), bevel=0)
    S.box("fog", (0, 4.2, 1.5), (30, 0.1, 5), (0.93, 0.95, 0.96), bevel=0)
    S.cyl("table", (0, 0.0, TOP - 0.03), 1.16, 0.06, WOOD, verts=128)
    S.cyl("table-foot", (0, 0.0, 0.28), 0.30, 0.56, (0.48, 0.34, 0.23))
    S.box("board", (CX, CY, TOP + 0.012), (8 * U + 0.08, 8 * U + 0.08, 0.03), (0.40, 0.27, 0.18), bevel=0.006)
    squares, pieces, cards = [], [], []
    for f in range(8):
        for r in range(8):
            squares.append(S.box(f"sq{f}{r}", at(f, r, -0.002), (U, U, 0.004), DARK if (f + r) % 2 == 0 else LIGHT, bevel=0).name)
    assert (0 + 0) % 2 == 0 and (7 + 0) % 2 == 1, "a dark square on their left, a light one on their right"
    for (f, r), k in start.items():
        n, p = f"piece{f}{r}", at(f, r)
        Y.lathe(n, p, [(1.12 * a, 1.12 * b) for a, b in SHAPE[k]], PIECE, 28)
        pieces.append(n)
        if k == "N":                                        # a neck and a head that looks to the other side
            pieces.append(S.capsule(n + "-neck", p + Vector((-0.012, 0, 0.05)), p + Vector((-0.006, 0, 0.125)), 0.026, PIECE).name)
            pieces.append(S.capsule(n + "-head", p + Vector((-0.004, 0, 0.135)), p + Vector((0.042, 0, 0.115)), 0.021, PIECE).name)
    for i, (_, (f, r)) in enumerate(PLAN):
        cards.append(S.box(f"card{i}", at(f, r, 0.006), (0.105, 0.105, 0.010), CARD, bevel=0.002).name)
    C.tla((-1.22, 0.74, 0), 1.04, facing=48, tail=-50)
    Y.dress((0.93, 0.88, 0.78))
    Y.look_down(-6)
    C.mac((-0.86, -0.50, TOP), 0.50, facing=52, aim_r=(20, 14, 0), aim_l=(20, 14, 0), mood="curious")
    every = squares + pieces + cards
    return {"gap": 40, "every": pieces + cards, "over": every + ["board"], "bare": every + ["board"], "least": {**{n: 0.25 for n in pieces}, **{n: 0.95 for n in cards}},
            "out": {"squares": 64, "pieces": len(start), "cards": len(cards), "plan": ["e2-e4", "g1-f3", "f1-c4"], "opposite": 0}}


if __name__ == "__main__":
    C.SKY = (0.93, 0.95, 0.96)
    hero.run(NAME, build, ((-0.12, -2.5, 3.1), (-0.12, 0.20, 0.60), 37), (-0.4, -0.4, 0.85), size=hero.SCENE)
