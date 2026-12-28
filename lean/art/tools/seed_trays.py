"""Seed trays of `erdos-835` for scenes, with k = 4: eight holes, four seeds, and a ribbon.

One colour class with k + 1 colours would be a Steiner system: every three of the eight seeds are in exactly one tray of the class. For k = 4 there is such a
class, with 14 trays. (The proof shows that five of them cannot share out all trays.)
"""
import itertools
import math

import scene as S

VIOLET, WOOD, HOLE = (0.50, 0.28, 0.70), (0.72, 0.52, 0.33), (0.30, 0.20, 0.14)
SEEDS = [(0.86, 0.22, 0.22), (0.97, 0.60, 0.16), (0.98, 0.88, 0.30), (0.42, 0.74, 0.34), (0.25, 0.72, 0.74), (0.25, 0.42, 0.84), (0.95, 0.56, 0.72), (0.98, 0.97, 0.93)]
W, H = 0.32, 0.17


def system():
    """The sets of four of the numbers 0 to 7 whose bitwise sum is 0."""
    blocks = [b for b in itertools.combinations(range(8), 4) if b[0] ^ b[1] ^ b[2] ^ b[3] == 0]
    assert len(blocks) == 14
    for t in itertools.combinations(range(8), 3):
        assert sum(set(t) <= set(b) for b in blocks) == 1, "every three seeds are in exactly one tray"
    return blocks


def upright(name, x, y, z, seeds, ribbon=True, wood=WOOD):
    """A tray that stands and shows its seeds to the viewer. Hole i is always at the same place, and seed i has always the same colour."""
    S.box(name, (x, y, z + H / 2), (W, 0.05, H), wood, bevel=0.008)
    names = [name]
    for i in range(8):
        hx, hz = x - 0.062 + 0.064 * (i % 4), z + H / 2 + (0.036 if i < 4 else -0.036)
        o = S.cyl(f"{name}-hole{i}", (hx, y - 0.0255, hz), 0.025, 0.006, HOLE, verts=32)
        o.rotation_euler = (math.radians(90), 0, 0)
        names.append(f"{name}-hole{i}")
        if i in seeds:
            S.sphere(f"{name}-seed{i}", (hx, y - 0.034, hz), (0.022, 0.014, 0.022), SEEDS[i])
            names.append(f"{name}-seed{i}")
    if ribbon:
        S.box(name + "-ribbon", (x - 0.122, y, z + H / 2), (0.036, 0.062, H + 0.012), VIOLET, bevel=0.004)
        names.append(name + "-ribbon")
    return names
