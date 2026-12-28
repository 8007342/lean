"""Block-out for the picture of the P versus NP page: a far, empty hedge maze on a hillside. All its paths are plain to see, and none is marked.

The maze is made by a search with a fixed seed. The program checks that one can come from every place to every other one, and that the maze has two gates. It does not draw a way.

    blender-python lean/art/tools/blockout_millennium_p_vs_np.py OUT_DIR [--draft]
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bpy  # noqa: E402,F401  (before mathutils)
import hero  # noqa: E402
import lookout as L  # noqa: E402

import random  # noqa: E402

NAME, COLS, ROWS, U = "millennium-p-vs-np", 14, 9, 1.55
HEDGE, PATH, HILL = (0.24, 0.42, 0.27), (0.86, 0.80, 0.64), (0.55, 0.69, 0.50)


def maze():
    rnd, seen, stack, open_ = random.Random(11), {(0, 0)}, [(0, 0)], set()
    while stack:
        c, r = stack[-1]
        near = [q for q in ((c + 1, r), (c - 1, r), (c, r + 1), (c, r - 1)) if 0 <= q[0] < COLS and 0 <= q[1] < ROWS and q not in seen]
        if not near:
            stack.pop()
            continue
        q = rnd.choice(near)
        open_.add(frozenset(((c, r), q)))
        seen.add(q)
        stack.append(q)
    assert len(seen) == COLS * ROWS and len(open_) == COLS * ROWS - 1, "every place can be reached, and there are no rings"
    return open_


def build():
    open_ = maze()
    L.ground()
    H = L.Slope(6.5, 55, -5.0, 30)
    hill = H.hill(COLS * U / 2 + 2.2, ROWS * U / 2 + 2.0, HILL)
    at = lambda c, r: ((c - COLS / 2) * U, (r - ROWS / 2) * U)
    floor = H.beam("floor", (at(0, 0)[0] + ROWS * U / 2, 0), (at(COLS, 0)[0] - ROWS * U / 2, 0), ROWS * U, 0.02, PATH)
    gates, walls = {((0, 0), (1, 0)), ((COLS - 1, ROWS), (COLS, ROWS))}, []
    for c in range(COLS + 1):                               # the hedges between two places, and the rim
        for r in range(ROWS + 1):
            for d, a, b in (((1, 0), (c, r - 1), (c, r)), ((0, 1), (c - 1, r), (c, r))):
                e = (c + d[0], r + d[1])
                if e[0] > COLS or e[1] > ROWS or ((c, r), e) in gates or frozenset((a, b)) in open_:
                    continue
                walls.append(H.beam(f"hedge{len(walls)}", at(c, r), at(*e), 0.34, 0.75, HEDGE))
    assert len(walls) == COLS * (ROWS + 1) + ROWS * (COLS + 1) - (COLS * ROWS - 1) - 2
    L.friends(H.at(0, 0))
    every = [hill, floor] + walls
    return {"every": [hill], "over": every, "bare": every, "least": {hill: 0.1}, "out": {"places": COLS * ROWS, "hedges": len(walls), "gates": 2, "markedPaths": 0, "peopleInTheMaze": 0}}


if __name__ == "__main__":
    hero.run(NAME, build, L.CAM, L.LIGHT)
