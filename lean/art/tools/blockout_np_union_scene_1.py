"""Block-out for scene-1 of `np-union`: two hints in one, with a mark on every bit.

The example of the page: the hint 10 for A and the hint 1 for B become the pairs 01, 00, 11. A piece of paper is one pair. Its sign is the mark, flat for A and round for B,
and its tone is the bit: brown paper is 1, white paper is 0. The signs are those of the two doors of the hero.

    blender-python lean/art/tools/blockout_np_union_scene_1.py OUT_DIR [--draft]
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
import blockout_np_union as U  # noqa: E402
import postroom as R  # noqa: E402


NAME, HINTS = "np-union-scene-1", {"flat": "10", "round": "1"}
TONE = {"1": (0.88, 0.70, 0.48), "0": (0.98, 0.96, 0.90)}


def mix(a, b):
    return [("0", c) for c in a] + [("1", c) for c in b]


def build():
    pairs = mix(HINTS["flat"], HINTS["round"])
    assert ["".join(p) for p in pairs] == ["01", "00", "11"], "the example of the page"
    assert all("".join(b for m, b in pairs if m == k) == HINTS[n] for k, n in (("0", "flat"), ("1", "round"))), "each checker finds its own hint"
    kinds = [("flat", "round")[int(m)] for m, _ in pairs]
    assert kinds == sorted(kinds), "all pieces with a flat mark come first"
    C.start(False)
    R.room((0.36, 0.40, 0.56), (0.40, 0.32, 0.28))
    h = R.desk("counter", 0.0, 0.10, 3.4, 1.30, 0.60, (0.46, 0.32, 0.22))
    box, x, y, w, d = [], -0.10, 0.42, 0.96, 0.34           # the open box, empty now
    S.box("box-floor", (x, y, h + 0.012), (w, d, 0.024), (0.60, 0.42, 0.26), bevel=0.003)
    for n, (dx, dy, a, b, t) in enumerate(((-w / 2, 0, 0.022, d, 0.11), (w / 2, 0, 0.022, d, 0.11), (0, 0, 0.022, d, 0.11), (0, -d / 2, w, 0.022, 0.11), (0, d / 2, w, 0.022, 0.11))):
        S.box(f"box{n}", (x + dx, y + dy, h + t / 2), (a, b, t), (0.72, 0.52, 0.32), bevel=0.004)
    box = ["box-floor"] + [f"box{n}" for n in range(5)]
    pieces, marks = [], []
    for i, (k, (_, bit)) in enumerate(zip(kinds, pairs)):
        px, py = -0.56 + 0.46 * i, -0.16
        pieces.append(S.box(f"piece{i}", (px, py, h + 0.008), (0.36, 0.40, 0.014), TONE[bit], bevel=0.002).name)
        if k == "flat":
            S.box(f"mark{i}", (px, py + 0.02, h + 0.018), (0.20, 0.065, 0.008), U.FLAT, bevel=0.002)
        else:
            S.cyl(f"mark{i}", (px, py + 0.02, h + 0.018), 0.085, 0.008, U.ROUND, verts=48)
        marks.append(f"mark{i}")
    C.tla((-0.98, 1.00, 0), 1.08, facing=16, tail=-66)
    Y.apron((0.13, 0.17, 0.38), (0.20, 0.26, 0.50), (0.62, 0.50, 0.24))
    Y.look_down(-8)
    C.mac((0.81, -0.02, h), 0.58, facing=-38, aim_l=(20, 14, 0), mood="happy")
    print("mac hand", Y.reach(-1, (0.60, -0.10, h + 0.13), "mac"))
    every = pieces + marks
    return {"every": every, "over": every + box, "bare": every + box, "held": [(-1, "mac")],
            "out": {"pieces": len(pieces), "marks": kinds, "bits": [b for _, b in pairs], "pairs": ["".join(p) for p in pairs], "compartments": 2}}


if __name__ == "__main__":
    hero.run(NAME, build, ((0.0, -2.35, 3.05), (0.0, 0.31, 0.66), 36), (-0.35, -0.5, 0.8), size=hero.SCENE)
