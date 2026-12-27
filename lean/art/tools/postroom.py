"""The post room for block-outs: a floor, a wall with pigeonholes, desks, and things of paper.

    import postroom as R
    R.room(wall, floor); R.holes(x0, z0, cols, rows); R.desk(name, x, y, w, d, h, color) -> height of its top
"""
import math
import random

import bpy
from mathutils import Vector

import courtyard as Y
import scene as S

WOOD, WOOD_D, PAPER, BRASS = (0.62, 0.44, 0.28), (0.44, 0.30, 0.19), (0.97, 0.94, 0.85), (0.84, 0.64, 0.28)
BACK = 1.55


def room(wall, floor):
    S.box("floor", (0, 0, -0.05), (12, 9, 0.1), floor, bevel=0)
    S.box("back", (0, BACK + 0.1, 1.6), (12, 0.2, 3.4), wall, bevel=0)
    S.box("skirting", (0, BACK - 0.02, 0.08), (12, 0.06, 0.16), WOOD_D, bevel=0.01)


def holes(x0, z0, cols, rows, w=0.27, h=0.21, papers=True):
    """A shelf of pigeonholes on the wall; some of them have envelopes."""
    W, H = cols * w, rows * h
    S.box("holes-back", (x0 + W / 2, BACK - 0.02, z0 + H / 2), (W, 0.03, H), (0.27, 0.19, 0.13), bevel=0)
    for c in range(cols + 1):
        S.box(f"holes-v{c}", (x0 + c * w, BACK - 0.12, z0 + H / 2), (0.022, 0.22, H + 0.022), WOOD, bevel=0.003)
    for r in range(rows + 1):
        S.box(f"holes-h{r}", (x0 + W / 2, BACK - 0.12, z0 + r * h), (W, 0.22, 0.022), WOOD, bevel=0.003)
    if papers:
        for c in range(cols):
            for r in range(rows):
                for k in range((3 * c + 5 * r) % 4):
                    S.box(f"holes-p{c}{r}{k}", (x0 + (c + 0.5) * w, BACK - 0.11, z0 + r * h + 0.03 + 0.024 * k), (w * 0.74, 0.16, 0.013), PAPER if k % 2 else (0.88, 0.82, 0.68), rot=(0, 0, 3 * k - 3), bevel=0.002)


def desk(name, x, y, w, d, h, color=WOOD):
    S.box(name, (x, y, h - 0.03), (w, d, 0.06), color, bevel=0.012)
    S.box(f"{name}-apron", (x, y - d / 2 + 0.06, h - 0.13), (w - 0.12, 0.03, 0.14), WOOD_D, bevel=0.006)
    for s in (-1, 1):
        for t in (-1, 1):
            S.box(f"{name}-leg{s}{t}", (x + s * (w / 2 - 0.08), y + t * (d / 2 - 0.07), (h - 0.06) / 2), (0.07, 0.07, h - 0.06), WOOD_D, bevel=0.008)
    return h


def lamp(x, y, z, shade):
    S.cyl("lamp-foot", (x, y, z + 0.012), 0.075, 0.024, BRASS)
    S.capsule("lamp-stem", (x, y, z), (x, y, z + 0.34), 0.012, BRASS)
    return Y.lathe("lamp-shade", (x, y, z + 0.29), [(0.0, 0.02), (0.13, 0.0), (0.12, 0.05), (0.06, 0.12), (0.0, 0.125)], shade)


def envelope(name, x, y, z, turn, w=0.30, d=0.20, seal=(0.72, 0.18, 0.16)):
    """A closed envelope that lies on its face: the flap is down, and a wax seal is on it. Three objects."""
    M = Vector((x, y, z))
    c, s = math.cos(math.radians(turn)), math.sin(math.radians(turn))
    P = lambda a, b, h: (M.x + c * a - s * b, M.y + s * a + c * b, M.z + h)
    S.box(name, tuple(M + Vector((0, 0, 0.009))), (w, d, 0.018), PAPER, rot=(0, 0, turn), bevel=0.003)
    Y.mesh(f"{name}-flap", [P(-w / 2, d / 2, 0.022), P(0, -0.02, 0.022), P(w / 2, d / 2, 0.022)], [(0, 1, 2)], (0.89, 0.83, 0.69))
    S.cyl(f"{name}-seal", P(0, -0.012, 0.028), 0.028, 0.014, seal, verts=24)
    return [name, f"{name}-flap", f"{name}-seal"]


def window(x, z, w, h, sky, stars=0):
    S.box("window", (x, BACK - 0.015, z), (w, 0.02, h), sky, bevel=0)
    for dx in (-w / 2, 0, w / 2):
        S.box(f"window-v{dx}", (x + dx, BACK - 0.04, z), (0.05, 0.05, h + 0.05), WOOD_D, bevel=0.004)
    for dz in (-h / 2, h / 2):
        S.box(f"window-h{dz}", (x, BACK - 0.04, z + dz), (w + 0.05, 0.05, 0.05), WOOD_D, bevel=0.004)
    rnd = random.Random(4)
    for i in range(stars):
        a, b = rnd.random(), rnd.random()
        S.sphere(f"star{i}", (x - w / 2 + 0.08 + a * (w - 0.16), BACK - 0.03, z - h / 2 + 0.08 + (h - 0.16) * b), (0.012,) * 3, (1, 0.96, 0.78))
