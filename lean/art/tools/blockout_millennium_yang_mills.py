"""Block-out for the picture of the Yang–Mills page: a far regular field of posts with wires between neighbours, and one square of four wires in the sun.

This is a field on a lattice in the plane. The question of the page is about four dimensions.

    blender-python lean/art/tools/blockout_millennium_yang_mills.py OUT_DIR [--draft]
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bpy  # noqa: E402,F401  (before mathutils)
from mathutils import Vector  # noqa: E402
import hero  # noqa: E402
import lookout as L  # noqa: E402
import scene as S  # noqa: E402

NAME, COLS, ROWS, U, H0 = "millennium-yang-mills", 11, 7, 2.1, 1.15
LIT, POST, WIRE, SUN, HILL = (6, 2), (0.42, 0.30, 0.22), (0.40, 0.46, 0.50), (1.0, 0.80, 0.22), (0.62, 0.74, 0.52)


def build():
    L.ground()
    H = L.Slope(6.5, 54, -5.0, 30)
    hill = H.hill((COLS - 1) * U / 2 + 2.6, (ROWS - 1) * U / 2 + 2.4, HILL)
    at = lambda c, r, h=0.0: H.at((c - (COLS - 1) / 2) * U, (r - (ROWS - 1) / 2) * U) + Vector((0, 0, h))
    posts = [S.capsule(f"post{c}-{r}", at(c, r, -0.2), at(c, r, H0 + 0.15), 0.13, POST).name for c in range(COLS) for r in range(ROWS)]
    c0, r0 = LIT
    ring = {frozenset(e) for e in (((c0, r0), (c0 + 1, r0)), ((c0 + 1, r0), (c0 + 1, r0 + 1)), ((c0 + 1, r0 + 1), (c0, r0 + 1)), ((c0, r0 + 1), (c0, r0)))}
    wires, lit = [], []
    for c in range(COLS):
        for r in range(ROWS):
            for q in ((c + 1, r), (c, r + 1)):
                if q[0] < COLS and q[1] < ROWS:
                    on = frozenset(((c, r), q)) in ring
                    n = S.capsule(f"wire{c}-{r}-{q[0]}-{q[1]}", at(c, r, H0), at(*q, H0), 0.15 if on else 0.055, SUN if on else WIRE).name
                    (lit if on else wires).append(n)
    assert len(lit) == 4 and len(wires) + 4 == ROWS * (COLS - 1) + COLS * (ROWS - 1)
    L.friends(at(c0, r0))
    every = [hill] + posts + wires + lit
    return {"every": lit, "over": every, "bare": every, "out": {"posts": len(posts), "columns": COLS, "rows": ROWS, "wires": len(wires) + 4, "litWires": 4}}


if __name__ == "__main__":
    hero.run(NAME, build, L.CAM, L.LIGHT)
