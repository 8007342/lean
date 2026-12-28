"""Block-out for scene-2 of `zeta-zeros-near-height`: what each term of the series is larger than its integral fits into one frame.

The exponent is 1/2. Board n goes from n to n + 1 and is 1/sqrt(n) long; the blue part lies under the curve 1/sqrt(t). The golden rest lies between
1/sqrt(n+1) and 1/sqrt(n). These ranges do not overlap, so each piece moves only sideways into the frame (term, norm_term_le in Proofs/ZetaZeros/Term.lean).

    blender-python lean/art/tools/blockout_zeta_zeros_near_height_scene_2.py OUT_DIR [--draft]
"""
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import bpy  # noqa: E402,F401  (before mathutils)
import blockout_classics as C  # noqa: E402
import courtyard as Y  # noqa: E402
import hero  # noqa: E402
import scene as S  # noqa: E402

NAME, N, U, V, LEFT, FOOT = "zeta-zeros-near-height-scene-2", 8, 0.300, 1.24, -1.44, -1.06
BLUE, GOLD, FLOOR, WOOD = (0.20, 0.32, 0.62), (1.0, 0.80, 0.26), (0.16, 0.18, 0.28), (0.60, 0.44, 0.30)
X0 = LEFT + U + 0.14                                        # where the first board begins


def curve(t):
    return 1 / math.sqrt(t)


def pieces():
    """The golden piece n as points (part of the width, height), against the clock; and its area."""
    P, area = [], []
    for n in range(1, N + 1):
        P.append([(k / 24, curve(n + k / 24)) for k in range(25)] + [(1.0, curve(n))])
        p = P[-1]
        exact = curve(n) - 2 * (math.sqrt(n + 1) - math.sqrt(n))
        drawn = sum(a[0] * b[1] - a[1] * b[0] for a, b in zip(p, p[1:] + p[:1])) / 2
        assert exact > 0 and abs(drawn - exact) < 2e-3 * exact + 1e-4
        area.append(exact)
    low, high = [min(z for _, z in p) for p in P], [max(z for _, z in p) for p in P]
    assert all(abs(a - curve(n + 1)) < 1e-12 and abs(b - curve(n)) < 1e-12 for n, (a, b) in enumerate(zip(low, high), 1))
    assert all(high[k + 1] <= low[k] + 1e-12 for k in range(N - 1)), "the heights do not overlap"
    assert round(area[0], 4) == 0.1716 and round(area[-1], 4) == 0.0104 and round(sum(area), 3) == 0.371
    return P, area


def build():
    P, area = pieces()
    C.start(False)
    Y.ground((0.52, 0.52, 0.64))
    y = lambda h: FOOT + V * h
    base = [S.box("frame-floor", (LEFT + U / 2, y(0.5), 0.008), (U, V, 0.016), FLOOR, bevel=0).name]
    for s in (0, 1):
        base.append(S.box(f"frame-x{s}", (LEFT + s * U + (2 * s - 1) * 0.016, y(0.5), 0.022), (0.032, V + 0.064, 0.044), WOOD, bevel=0).name)
        base.append(S.box(f"frame-y{s}", (LEFT + U / 2, y(s) + (2 * s - 1) * 0.016, 0.022), (U, 0.032, 0.044), WOOD, bevel=0).name)
    blue, gold, moved = [], [], []
    for n, p in enumerate(P, 1):
        x = X0 + (n - 1) * U
        g = 0.004                                           # a thin joint between two boards
        w = lambda x0, q: [(x0 + g + u * (U - 2 * g), y(h)) for u, h in q]
        blue.append(Y.prism(f"under{n}", [(x + g, y(0)), (x + U - g, y(0))] + w(x, p[:-1])[::-1], 0.0, 0.020, BLUE, bevel=0).name)
        gold.append(Y.prism(f"rest{n}", w(x, p), 0.0, 0.022, GOLD, bevel=0).name)
        moved.append(Y.prism(f"moved{n}", w(LEFT, p), 0.016, 0.026, GOLD, bevel=0).name)
        shift = LEFT - x
        assert all(abs(a[0] + shift - b[0]) < 1e-9 and a[1] == b[1] for a, b in zip(w(x, p), w(LEFT, p))), "only sideways"
    C.mac((-1.30, 1.04, 0), 0.60, facing=22, aim_r=(20, 14, 0), aim_l=(20, 14, 0), mood="curious")
    C.tla((1.40, 0.98, 0), 0.90, facing=-24)
    Y.tail_out(1)
    Y.look_down(-6)
    every = blue + gold + moved
    return {"every": every, "over": every + base, "bare": every + base, "gap": 40, "least": {n: 0.55 for n in every},
            "out": {"exponent": "1/2", "areas": [round(a, 4) for a in area], "together": round(sum(area), 4), "frame": 1}}

if __name__ == "__main__":
    hero.run(NAME, build, ((0.0, -2.60, 3.90), (0.0, 0.24, 0.05), 39, False), (-0.4, -0.4, 0.85), size=hero.SCENE)
