"""The pot bench of `erdos-1084-easy-upper-d2` for scenes: a pot is a point with its circle of width 1, and "upwards" is away from the viewer."""
import math

import blockout_classics as C
import courtyard as Y
import scene as S

TOP, SHEETS, STICK = 0.42, ((0.70, 0.84, 0.72), (0.96, 0.84, 0.56), (0.70, 0.82, 0.90)), (0.93, 0.86, 0.68)


def start(depth=1.36):
    C.start(False)
    S.box("floor", (0, 0, -0.05), (30, 30, 0.1), (0.72, 0.70, 0.62), bevel=0)
    S.box("glass", (0, 3.2, 1.5), (30, 0.05, 6), (0.80, 0.90, 0.86), bevel=0)
    for i in range(-3, 4):
        S.box(f"glass-post{i}", (1.3 * i + 0.65, 3.12, 1.5), (0.09, 0.09, 6), (0.93, 0.94, 0.90), bevel=0.006)
    S.box("bench", (0, 0, TOP - 0.04), (2.9, depth, 0.08), (0.70, 0.52, 0.36), bevel=0.012)
    for x in (-1.3, 1.3):
        for y in (-0.5, 0.5):
            S.box(f"bench-leg{x}{y}", (x, y, (TOP - 0.08) / 2), (0.09, 0.09, TOP - 0.08), (0.52, 0.37, 0.25), bevel=0.008)


def slice_(k, tip, r):
    """Slice k = 0, 1, 2: the directions from 60 k degrees up to, but not including, 60 (k + 1)."""
    a = [math.radians(60 * k + 60 * i / 24) for i in range(25)]
    Y.prism(f"slice{k}", [tip] + [(tip[0] + r * math.cos(t), tip[1] + r * math.sin(t)) for t in a], TOP + 0.001, TOP + 0.007, SHEETS[k], bevel=0)
    return f"slice{k}"


def rib(name, tip, deg, r):
    t = math.radians(deg)
    S.capsule(name, (tip[0], tip[1], TOP + 0.018), (tip[0] + r * math.cos(t), tip[1] + r * math.sin(t), TOP + 0.018), 0.012, STICK)
    return name


def pot(name, x, y, r, h, z=TOP):
    """A pot with a small seedling at its centre: the point."""
    S.pot(name, x, y, z, r, h)
    S.capsule(name + "-stem", (x, y, z + h), (x, y, z + h + 0.035), 0.007, C.GREEN_D)
    S.sphere(name + "-bud", (x, y, z + h + 0.045), (0.022, 0.022, 0.016), C.GREEN)
    return [name, name + "-rim", name + "-soil", name + "-stem", name + "-bud"]
