"""The checking shelf of `sat-in-np`: three flag posts, and a tray with two tokens for each clause of the formula.

The formula is the example of the page, (x or not y) and (y or z). A flag that is up means true. A token stands upright if its literal is true, and lies flat
if it is not. The programs only say which variables are true; the tokens follow from the formula.
"""
import math

import courtyard as Y
import scene as S

FORMULA = ((("x", True), ("y", False)), (("y", True), ("z", True)))     # clause by clause: a variable, and whether it stands as it is
VIOLET, VIOLET_D, BIRCH, BIRCH_D, CHALK, POST, LEAF = (0.52, 0.36, 0.70), (0.40, 0.27, 0.56), (0.88, 0.77, 0.58), (0.72, 0.58, 0.40), (0.97, 0.95, 0.90), (0.50, 0.36, 0.25), (0.42, 0.58, 0.32)


def values(true):
    """The value of each literal, clause by clause, if exactly the variables in `true` are true."""
    return [[(v in true) == plain for v, plain in clause] for clause in FORMULA]


def flags(true, xs, y, z, tall=0.62):
    """Three posts with one flag each: at the top if the variable is true, at the foot if not."""
    out = []
    for name, x in zip("xyz", xs):
        S.cyl(f"foot-{name}", (x, y, z + 0.015), 0.062, 0.03, POST)
        S.capsule(f"post-{name}", (x, y, z), (x, y, z + tall), 0.013, POST)
        S.sphere(f"knob-{name}", (x, y, z + tall + 0.012), (0.022,) * 3, BIRCH)
        low = z + (tall - 0.19 if name in true else 0.055)
        Y.front(f"flag-{name}", [(x + 0.014, low), (x + 0.235, low + 0.085), (x + 0.014, low + 0.17)], y - 0.006, y + 0.006, VIOLET)
        out += [f"foot-{name}", f"post-{name}", f"knob-{name}", f"flag-{name}"]
    return out


def tray(name, x, y, z, lit, w=0.62, d=0.32, r=0.088):
    """A shallow tray with two tokens; `lit` are the values of its two literals."""
    out, t = [S.box(name, (x, y, z + 0.010), (w, d, 0.020), BIRCH_D, bevel=0.004).name], 0.020
    for k, (dx, dy, a, b) in enumerate(((0, -1, w, t), (0, 1, w, t), (-1, 0, t, d), (1, 0, t, d))):
        out.append(S.box(f"{name}-side{k}", (x + dx * (w - t) / 2, y + dy * (d - t) / 2, z + 0.026), (a, b, 0.052), BIRCH, bevel=0.003).name)
    for k, up in enumerate(lit):
        px = x + (-1, 1)[k] * 0.145
        o = S.cyl(f"{name}-token{k}", (px, y, z + 0.020 + (r if up else 0.019)), r, 0.038, VIOLET_D, verts=64)      # plain: a disc with a middle of another colour looks like an eye
        if up:
            o.rotation_euler = (math.radians(90), 0, 0)
        out.append(o.name)
    return out


def strip(x, y, z):
    """The list of what is true: a strip of paper with one pressed leaf."""
    S.box("strip", (x, y, z + 0.003), (0.56, 0.13, 0.005), CHALK, bevel=0.001)
    pts = [(x + 0.085 * math.cos(a), y + 0.040 * math.sin(a) * abs(math.cos(a / 2)) ** 0.6) for a in [2 * math.pi * i / 40 for i in range(40)]]
    Y.prism("leaf", pts, z + 0.006, z + 0.010, LEAF, bevel=0)
    S.capsule("leaf-stem", (x - 0.12, y, z + 0.009), (x + 0.075, y, z + 0.012), 0.0035, (0.30, 0.44, 0.24))
    return ["strip", "leaf", "leaf-stem"]
