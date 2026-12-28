"""Block-out for scene-2 of `dominoes`: a covered tray of 4 by 5, and the same covering after two new rows have come in.

The main idea of the proof, `insert_two_rows`. Asserted: each domino across the cut becomes two standing ones, one on each side of the seam between the
new rows; in every other column one new domino stands on the two new squares; all others and the holes are the same, or two rows further down.

    blender-python lean/art/tools/blockout_dominoes_scene_2.py OUT_DIR [--draft]
"""
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import bpy  # noqa: E402
from mathutils import Vector  # noqa: E402
import blockout_classics as C  # noqa: E402
import courtyard as Y  # noqa: E402
import hero  # noqa: E402
import scene as S  # noqa: E402

import blockout_dominoes as D  # noqa: E402

NAME, M, N, CUT, U, Z = "dominoes-scene-2", 4, 5, 2, 0.215, 0.09
HOLES = [(0, 2), (3, 2)]
OLD, ACROSS, NEW = D.WALNUT, (0.90, 0.62, 0.20), (0.93, 0.84, 0.66)


def cover():
    """The first covering, in the order of the squares, with dominoes across the cut in three columns.

    The two upper rows have 9 squares without the hole, so the number of dominoes across the cut is odd."""
    assert sorted((r + c) % 2 for r, c in HOLES) == [0, 1], "one dark and one light hole"
    free, out = {(r, c) for r in range(M) for c in range(N)} - set(HOLES), []

    def go():
        if not free:
            return sum(a[0] == CUT - 1 and b[0] == CUT for a, b in out) == 3
        r, c = min(free)
        for q in ((r, c + 1), (r + 1, c)):
            if q in free:
                free.difference_update({(r, c), q})
                out.append(((r, c), q))
                if go():
                    return True
                out.pop()
                free.update({(r, c), q})
        return False

    assert go()
    return out


def insert(T):
    down = lambda s: s if s[0] < CUT else (s[0] + 2, s[1])
    across = [t for t in T if t[0][0] == CUT - 1 and t[1][0] == CUT]
    cols = {a[1] for a, _ in across}
    halves = [t for a, b in across for t in ((a, (CUT, a[1])), ((CUT + 1, a[1]), down(b)))]
    fresh = [((CUT, c), (CUT + 1, c)) for c in range(N) if c not in cols]
    rest = [(down(a), down(b)) for a, b in T if (a, b) not in across]
    H, all_ = [down(h) for h in HOLES], halves + fresh + rest
    on = [q for t in all_ for q in t]
    assert len(on) == len(set(on)) and set(on) | set(H) == {(r, c) for r in range(M + 2) for c in range(N)} and not set(on) & set(H), "the larger tray is covered"
    assert len(halves) == 2 * len(across) == 6 and len(fresh) == N - len(across) == 2, "both kinds of columns occur"
    assert all(abs(a[0] - b[0]) + abs(a[1] - b[1]) == 1 for a, b in all_)
    return across, halves, fresh, rest, H


def domino(name, a, b, at, tone):
    """One domino as one object; each half has the colour of its own square: `tone(square)`."""
    e, h, v, f = 0.024, 0.052, [], []
    (xa, ya, z), (xb, yb, _) = at(*a), at(*b)
    x0, x1, y0, y1 = min(xa, xb) - U / 2 + e, max(xa, xb) + U / 2 - e, min(ya, yb) - U / 2 + e, max(ya, yb) + U / 2 - e
    xm, ym, flat = (xa + xb) / 2, (ya + yb) / 2, a[0] == b[0]
    boxes = [((x0, xm, y0, y1), a if xa < xb else b), ((xm, x1, y0, y1), b if xa < xb else a)] if flat else [((x0, x1, ym, y1), a if ya > yb else b), ((x0, x1, y0, ym), b if ya > yb else a)]
    for (p, q, r, s), _ in boxes:
        k = len(v)
        v += [(p, r, z), (q, r, z), (q, s, z), (p, s, z), (p, r, z + h), (q, r, z + h), (q, s, z + h), (p, s, z + h)]
        f += [tuple(k + i for i in g) for g in ((3, 2, 1, 0), (4, 5, 6, 7), (0, 1, 5, 4), (1, 2, 6, 5), (2, 3, 7, 6), (3, 0, 4, 7))]
    o = Y.mesh(name, v, f, tone(boxes[0][1]))
    o.data.materials.append(S.mat(tone(boxes[1][1])))
    for i, g in enumerate(o.data.polygons):
        g.material_index = i // 6
    return o.name


def tray(name, cx, cy, rows, holes, new=()):
    w, d, t = N * U, rows * U, 0.055
    at = lambda r, c: Vector((cx + (c - (N - 1) / 2) * U, cy + ((rows - 1) / 2 - r) * U, Z + 0.075))
    out = [S.box(name, (cx, cy, Z + 0.025), (w + 2 * t, d + 2 * t, 0.05), D.WOOD, bevel=0.008).name]
    for s in (-1, 1):
        out.append(S.box(f"{name}-y{s}", (cx, cy + s * (d + t) / 2, Z + 0.06), (w + 2 * t, t, 0.09), D.WOOD, bevel=0.008).name)
        for r in range(rows):                               # the frame is paler beside the new rows
            out.append(S.box(f"{name}-x{s}-{r}", (cx + s * (w + t) / 2, at(r, 0).y, Z + 0.06), (t, U, 0.09), NEW if r in new else D.WOOD, bevel=0.002).name)
    for r in range(rows):
        for c in range(N):
            p, hole = at(r, c), (r, c) in holes
            out.append(S.box(f"{name}-sq{r}{c}", (p.x, p.y, Z + (0.052 if hole else 0.062)), (U, U, 0.006 if hole else 0.026), D.PIT if hole else D.LIGHT if (r + c) % 2 else D.DARK, bevel=0).name)
    return out, at


def build():
    T = cover()
    across, halves, fresh, rest, H = insert(T)
    C.start(False)
    Y.ground((0.74, 0.68, 0.60))
    S.box("step", (0, 0.45, 0.045), (4.9, 3.5, Z), D.STEP, bevel=0.02)
    S.box("wall", (0, 3.0, 1.5), (12, 0.3, 3.0), (0.95, 0.86, 0.70), bevel=0)
    a, at = tray("before", -0.80, -0.10, M, HOLES)
    b, to = tray("after", 0.62, -0.10, M + 2, H, (CUT, CUT + 1))
    dom, new = [], lambda s: s[0] in (CUT, CUT + 1)
    for i, t in enumerate(T):
        dom.append(domino(f"before-d{i}", *t, at, lambda s, t=t: ACROSS if t in across else OLD))
    for k, (kind, old) in enumerate(((halves, ACROSS), (fresh, NEW), (rest, OLD))):
        for i, t in enumerate(kind):
            dom.append(domino(f"after-d{k}{i}", *t, to, lambda s, old=old: NEW if new(s) else old))
    y = at(CUT, 0).y + U / 2                                # a cord over the left tray shows where the cut is
    cut = [S.capsule("cut", (-0.80 - N * U / 2 - 0.13, y, Z + 0.150), (-0.80 + N * U / 2 + 0.13, y, Z + 0.150), 0.010, (0.78, 0.16, 0.14)).name]
    C.tla((-0.80, 1.10, Z), 0.90, facing=8)
    Y.tail_out(-1)
    Y.dress((0.93, 0.88, 0.78))
    Y.waistcoat(D.PINE, (0.28, 0.48, 0.38))
    Y.look_down(-8)
    C.mac((1.66, 0.30, Z), 0.56, facing=-36, aim_r=(20, 14, 0), aim_l=(20, 14, 0), mood="happy")
    every = dom + cut
    return {"every": every, "over": every + a + b, "bare": every + a + b, "gap": 40, "least": {n: 0.5 for n in every},
            "out": {"before": [M, N], "after": [M + 2, N], "holes": HOLES, "holesAfter": H, "dominoes": len(T), "acrossTheCut": len(across), "fromThem": len(halves), "newOnes": len(fresh), "dominoesAfter": len(halves + fresh + rest)}}


if __name__ == "__main__":
    C.SKY = (0.95, 0.86, 0.70)
    hero.run(NAME, build, ((0.02, -3.0, 3.35), (0.02, 0.32, 0.16), 37, False), (-0.45, -0.4, 0.8), size=hero.SCENE)
