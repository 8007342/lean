"""Block-out for scene-2 of `fibonacci-nim`: the same pile of eleven coins with the limit 2 and with the limit 4.

The rule is `fibNimWinning_iff` in FibNim/Game.lean: the player whose turn it is can force a win exactly if the smallest part of the pile is not larger than the limit.
The program plays all games from 1 to 40 coins with every limit. The rakes are as wide as two and as four coins of the row.

    blender-python lean/art/tools/blockout_fibonacci_nim_scene_2.py OUT_DIR [--draft]
"""
import functools
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import blockout_classics as C  # noqa: E402
import courtyard as Y  # noqa: E402
import hero  # noqa: E402
import scene as S  # noqa: E402

import blockout_fibonacci_nim as N  # noqa: E402

NAME, COINS, LIMITS = "fibonacci-nim-scene-2", 11, (2, 4)
TOP, R, D, MID = 0.24, 0.084, 0.190, 0.62                    # D: from one coin to the next; MID: the middle of each side
RAKE = (0.50, 0.32, 0.20)


@functools.lru_cache(None)
def wins(n, limit):
    return any(not wins(n - k, 2 * k) for k in range(1, min(n, limit) + 1))


def check_numbers():
    assert all(wins(n, c) == (N.split(n)[-1] <= c) for n in range(1, 41) for c in range(1, n + 1)), "the rule"
    parts = N.split(COINS)
    assert parts == [8, 3] and [wins(COINS, c) for c in LIMITS] == [False, True]
    start = [(12, 1), (13, 2)]                              # (coins before, coins that the other player just took)
    assert [(n - k, 2 * k) for n, k in start] == [(COINS, c) for c in LIMITS], "both moments come up in a game"
    return parts, start


def build():
    parts, start = check_numbers()
    C.start(False)
    Y.ground(N.MOSS)
    Y.wall(3.5, (0.92, 0.86, 0.74), (0.66, 0.50, 0.38), h=1.4)
    S.cyl("table", (0, -0.34, TOP - 0.05), 1.62, 0.1, N.STONE, verts=128)
    S.cyl("table-foot", (0, -0.34, 0.09), 0.6, 0.2, N.STONE_D)
    coins, rakes = [], []
    for s, limit in zip((-1, 1), LIMITS):
        cx, side = s * MID, "left" if s < 0 else "right"
        eight = [(cx + (i % 4 - 1.5) * D, 0.52 - D * (i // 4)) for i in range(8)]
        three = [(cx + (i - 1) * D, -0.10) for i in range(3)]
        for g, pts in ((8, eight), (3, three)):
            assert len(pts) == g
            for i, (x, y) in enumerate(pts):
                coins.append(Y.lathe(f"{side}{g}-{i}", (x, y, TOP), [(0.0, 0.0), (R, 0.0), (R, 0.026), (0.83 * R, 0.026), (0.80 * R, 0.019), (0.0, 0.019)], N.GOLD, 40).name)
        w = limit * D                                       # the head lies along the row, from the left end of the row
        x0 = three[0][0] - D / 2
        y = -0.10 - R - 0.075
        assert sum(x0 <= x - R and x + R <= x0 + w for x, _ in three) == min(limit, 3) and round(w / D) == limit
        mid = x0 + w / 2
        rakes.append(S.box(f"rake-{side}", (mid, y, TOP + 0.03), (w, 0.05, 0.06), RAKE, bevel=0.008).name)
        rakes.append(S.capsule(f"stick-{side}", (mid, y - 0.02, TOP + 0.035), (mid, y - 0.50, TOP + 0.02), 0.017, (0.70, 0.50, 0.30)).name)
    assert len(coins) == 2 * COINS
    cord = [C.tube("cord", [(0.0, 0.72, TOP + 0.012), (0.012, 0.3, TOP + 0.012), (-0.012, -0.3, TOP + 0.012), (0.0, -0.92, TOP + 0.012)], 0.013, (0.30, 0.42, 0.26)).name]
    C.mac((-1.36, 1.18, 0), 0.58, facing=22, aim_r=(20, 14, 0), aim_l=(20, 14, 0), mood="curious")
    C.tla((1.42, 1.06, 0), 0.92, facing=-24)
    Y.tail_out(1)
    Y.waistcoat((0.47, 0.31, 0.20), (0.60, 0.42, 0.28))
    Y.look_down(-6)
    every = coins + rakes + cord
    return {"every": every, "over": every, "bare": every, "gap": 40, "least": {n: 0.9 for n in coins},
            "out": {"coinsOnEachSide": COINS, "parts": parts, "limits": LIMITS, "canForceAWin": [False, True], "before": start}}


if __name__ == "__main__":
    hero.run(NAME, build, ((0.0, -2.75, 3.60), (0.0, 0.28, 0.12), 38, False), (-0.35, -0.5, 0.85), size=hero.SCENE)
