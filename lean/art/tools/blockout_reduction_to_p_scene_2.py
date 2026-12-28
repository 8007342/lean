"""Block-out for scene-2 of `reduction-to-p`: a pile of three tokens is moved twice, so its order is turned round and then right again.

The three trays are the output stack of the translator, the spare stack and the input stack of the second machine (handoffRun). It is one pile at three
moments; the arrows say so. Each way takes one step for each token and one more that finds nothing left.

    blender-python lean/art/tools/blockout_reduction_to_p_scene_2.py OUT_DIR [--draft]
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import bpy  # noqa: E402,F401  (before mathutils)
import blockout_classics as C  # noqa: E402
import courtyard as Y  # noqa: E402
import hero  # noqa: E402
import scene as S  # noqa: E402

NAME, X, ROW, TOP, R, H = "reduction-to-p-scene-2", 0.86, -0.52, 0.16, 0.160, 0.115
COLOUR = {"red": (0.86, 0.28, 0.22), "yellow": (0.98, 0.78, 0.26), "blue": (0.24, 0.44, 0.80)}
WOOD, DESK, ARROW = (0.50, 0.33, 0.21), (0.80, 0.64, 0.44), (0.97, 0.95, 0.88)


def run():
    """The piles from below to the top at the three moments, and the steps."""
    out, spare, into, steps, seen = ["blue", "yellow", "red"], [], [], 0, []
    seen.append(list(out))
    for a, b in ((out, spare), (spare, into)):
        while True:
            steps += 1
            if not a:
                break
            b.append(a.pop())
        seen.append(list(b))
    assert seen[0] == seen[2] == seen[1][::-1] != seen[1] and steps == 2 * 3 + 2 == 8 and not out and not spare
    return seen, steps


def build():
    seen, steps = run()
    C.start(False)
    Y.ground((0.56, 0.44, 0.35))
    S.box("wall", (0, 2.6, 1.5), (14, 0.2, 3.0), (0.80, 0.82, 0.80), bevel=0)
    S.box("desk", (0, ROW - 0.02, TOP / 2), (3.30, 1.10, TOP), DESK, bevel=0.02)
    trays, tokens, arrows = [], [], []
    for k, pile in enumerate(seen):
        x = (k - 1) * X
        trays.append(S.cyl(f"tray{k}", (x, ROW, TOP + 0.02), R + 0.06, 0.04, WOOD, verts=64).name)
        for i, c in enumerate(pile):
            z = TOP + 0.04 + i * H
            tokens.append(Y.lathe(f"token{k}-{i}", (x, ROW, z), [(0.0, 0.0), (R - 0.012, 0.0), (R, 0.012), (R, H - 0.020), (R - 0.012, H - 0.008), (0.0, H - 0.008)], COLOUR[c], 48).name)
    for k in (0, 1):                                        # one flat arrow from each moment to the next
        a, b, w = (k - 1) * X + R + 0.10, k * X - R - 0.10, 0.030
        y = ROW - 0.02
        arrows.append(Y.prism(f"arrow{k}", [(a, y - w), (b - 0.14, y - w), (b - 0.14, y - 0.095), (b, y), (b - 0.14, y + 0.095), (b - 0.14, y + w), (a, y + w)], TOP, TOP + 0.014, ARROW, bevel=0).name)
    C.mac((-1.40, 1.16, 0), 0.60, facing=22, aim_r=(20, 14, 0), aim_l=(20, 14, 0), mood="curious")
    C.tla((1.42, 1.12, 0), 0.92, facing=-24)
    Y.tail_out(1)
    Y.look_down(-6)
    every = tokens + arrows + trays
    return {"every": every, "over": every, "bare": every, "gap": 40, "least": {n: 0.3 for n in tokens + trays},
            "out": {"pilesFromBelow": seen, "steps": steps}}


if __name__ == "__main__":
    hero.run(NAME, build, ((0.0, -3.4, 3.0), (0.0, 0.26, 0.16), 39, False), (-0.35, -0.6, 0.75), size=hero.SCENE)
