"""Block-out for scene-2 of `mathlib-sperner`: one side of the big triangle, and a door on each piece whose ends have two colours.

The outer doors of the triangle are these pieces. By the lemma for a segment their number is odd (sperner_simplex). Only two colours occur here,
because the third one may not stand on this side.

    blender-python lean/art/tools/blockout_mathlib_sperner_scene_2.py OUT_DIR [--draft]
"""
import itertools
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import bpy  # noqa: E402,F401  (before mathutils)
import blockout_classics as C  # noqa: E402
import courtyard as Y  # noqa: E402
import hero  # noqa: E402
import scene as S  # noqa: E402

NAME, STEP, ROW = "mathlib-sperner-scene-2", 0.40, -0.22
STUDS = "RTTRRRTT"
COLOUR = {"R": (0.86, 0.26, 0.20), "T": (0.12, 0.56, 0.54)}
STONE, STONE_D, WOOD, DARK = (0.90, 0.86, 0.76), (0.66, 0.62, 0.55), (0.64, 0.42, 0.24), (0.42, 0.27, 0.16)


def doors(row):
    return [i for i, (a, b) in enumerate(zip(row, row[1:])) if a != b]


def check_numbers():
    for n in range(2, 15):
        assert all(len(doors(("R", *m, "T"))) % 2 == 1 for m in itertools.product("RT", repeat=n - 2)), "an odd number of changes"
    assert STUDS[0] == "R" and STUDS[-1] == "T" and len(STUDS) == 8 and doors(STUDS) == [0, 2, 5]
    return doors(STUDS)


def build():
    at = check_numbers()
    C.start(False)
    Y.ground((0.78, 0.70, 0.60))
    n = len(STUDS)
    X = [(i - (n - 1) / 2) * STEP for i in range(n)]
    base = [S.box("strip", (0, ROW, 0.02), (n * STEP + 0.08, 0.46, 0.04), STONE, bevel=0.012).name]
    base.append(S.box("line", (0, ROW, 0.042), ((n - 1) * STEP, 0.022, 0.006), STONE_D, bevel=0).name)
    studs = [Y.lathe(f"stud{i}", (X[i], ROW, 0.04), [(0.0, 0.0), (0.082, 0.0), (0.082, 0.018), (0.062, 0.045), (0.03, 0.058), (0.0, 0.06)], COLOUR[c]).name for i, c in enumerate(STUDS)]
    frames, leaves = [], []
    for k, i in enumerate(at):                              # an open door across the piece, wide enough to go through
        x = (X[i] + X[i + 1]) / 2
        w, h = 0.19, 0.30
        for s in (-1, 1):
            frames.append(S.box(f"post{k}{s}", (x + s * w / 2, ROW, 0.04 + h / 2), (0.028, 0.04, h), DARK, bevel=0.004).name)
        frames.append(S.box(f"lintel{k}", (x, ROW, 0.04 + h + 0.012), (w + 0.05, 0.05, 0.03), DARK, bevel=0.004).name)
        o = S.box(f"leaf{k}", (x + w / 2 + 0.012, ROW + 0.095, 0.04 + h / 2), (0.016, 0.15, h - 0.03), WOOD, bevel=0.003)
        leaves.append(o.name)
    C.mac((-1.30, 1.06, 0), 0.60, facing=22, aim_r=(20, 14, 0), aim_l=(20, 14, 0), mood="curious")
    C.tla((1.40, 1.00, 0), 0.92, facing=-24)
    Y.tail_out(1)
    Y.look_down(-6)
    every = studs + frames + leaves
    return {"every": every, "over": every + base, "bare": every + base, "gap": 40, "least": {**{f: 0.5 for f in frames}, **{f: 0.3 for f in leaves}},
            "out": {"studs": STUDS, "doorsAfterStud": at, "doors": len(at)}}


if __name__ == "__main__":
    hero.run(NAME, build, ((0.0, -3.1, 3.05), (0.0, 0.30, 0.10), 38, False), (-0.3, -0.5, 0.85), size=hero.SCENE)
