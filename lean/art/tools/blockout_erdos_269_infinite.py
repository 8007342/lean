"""Block-out for the hero of `erdos-269-infinite`: open crates that only grow, over each a drop of light that only shrinks, and a jar with the sum.

Crate n stands for L(n), the least common multiple of 1, ..., n (the case where P is the set of all primes); its width grows with log L(n). The volume of
drop n is 1 / L(n), and the light in the jar has exactly the volume of all the drops together. L(5) = L(6), so the sixth crate is as wide as the fifth;
it is cut by the edge of the picture, where the row goes on.

    blender-python lean/art/tools/blockout_erdos_269_infinite.py OUT_DIR [--draft]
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

NAME, TOP, R1, RJ, JH, JX = "erdos-269-infinite", 0.46, 0.105, 0.115, 0.34, -0.72
PINE, INSIDE, GOLD, GLASS, WOOD = (0.86, 0.70, 0.46), (0.50, 0.37, 0.25), (1.0, 0.84, 0.36), (0.72, 0.86, 0.90), (0.62, 0.45, 0.30)


def drop(name, x, y, z, vol):
    """A drop with a pointed top as one object; its volume is `vol`, measured on the mesh and scaled."""
    prof = [(0, -1.0), (0.38, -0.92), (0.71, -0.71), (0.92, -0.38), (1.0, 0.0), (0.92, 0.36), (0.72, 0.72), (0.45, 1.12), (0.18, 1.52), (0, 1.80)]
    v0 = sum(math.pi * (b[1] - a[1]) * (a[0] ** 2 + a[0] * b[0] + b[0] ** 2) / 3 for a, b in zip(prof, prof[1:]))
    s = (vol / v0) ** (1 / 3)
    Y.lathe(name, (x, y, z + s), [(s * r, s * h) for r, h in prof], GOLD, 40)
    return s


def build():
    L = [math.lcm(*range(1, n + 1)) for n in range(1, 60)]
    assert L[:7] == [1, 2, 6, 12, 60, 60, 420]
    unit = 4 / 3 * math.pi * R1 ** 3                         # the volume of the first drop
    total = unit * math.fsum(1 / a for a in L)
    level = total / (math.pi * RJ ** 2)
    assert 0.5 * JH < level < 0.95 * JH, level
    wide = [0.17 + 0.046 * math.log2(a) for a in L[:7]]
    C.start(False)
    S.box("floor", (0, 0, -0.05), (40, 30, 0.1), (0.78, 0.75, 0.66), bevel=0)
    S.box("glass", (0, 4.6, 2), (40, 0.05, 6), (0.86, 0.93, 0.90), bevel=0)
    for i in range(-4, 5):
        S.box(f"glass-post{i}", (1.5 * i + 0.3, 4.5, 2), (0.09, 0.09, 6), (0.98, 0.97, 0.93), bevel=0.006)
    S.box("table", (8.62, 0, TOP - 0.035), (20.0, 0.95, 0.07), WOOD, bevel=0.01)              # from x = -1.38 out of the picture on the right
    for i in range(3):
        S.box(f"leg{i}", (-1.22 + 1.45 * i, -0.36, (TOP - 0.07) / 2), (0.09, 0.09, TOP - 0.07), (0.50, 0.36, 0.24), bevel=0.006)
    crates, drops, x, t = [], [], -0.40, 0.016
    for n, s in enumerate(wide, 1):
        x += s / 2
        h, y = 0.62 * s, -0.04
        S.box(f"crate{n}", (x, y, TOP + 0.01), (s, s, 0.02), INSIDE, bevel=0)
        crates.append(f"crate{n}")
        for k, (dx, dy, a, b) in enumerate(((0, -1, s, t), (0, 1, s, t), (-1, 0, t, s), (1, 0, t, s))):
            crates.append(S.box(f"crate{n}-side{k}", (x + dx * (s - t) / 2, y + dy * (s - t) / 2, TOP + h / 2), (a, b, h), PINE, bevel=0.002).name)
        drop(f"drop{n}", x, y, TOP + 0.62 * wide[4] + 0.16, unit / L[n - 1])
        drops.append(f"drop{n}")
        x += s / 2 + 0.075
    assert all(b >= a for a, b in zip(wide, wide[1:])) and all(b > a for a, b in zip(wide[:5], wide[1:5])), "the crates that are seen whole only grow"
    jar = [S.cyl("light", (JX, 0.0, TOP + 0.012 + level / 2), RJ, level, GOLD).name]
    for n, z in (("foot", 0.008), ("rim", JH)):
        jar.append(C.torus(f"jar-{n}", (JX, 0.0, TOP + z), RJ + 0.010, 0.009, GLASS).name)
    for s in (-1, 1):
        jar.append(S.capsule(f"jar-side{s}", (JX + s * (RJ + 0.010), 0, TOP + 0.008), (JX + s * (RJ + 0.010), 0, TOP + JH), 0.008, GLASS).name)
    C.mac((-1.14, -0.06, TOP), 0.46, facing=26, aim_r=(20, 14, 0), aim_l=(20, 14, 0), mood="happy")
    C.tla((-1.88, 0.42, 0), 1.05, facing=22)
    Y.tail_out(-1)
    Y.apron((0.80, 0.62, 0.40), (0.70, 0.52, 0.32))
    every = drops[:5] + [f"crate{n}-side0" for n in range(1, 6)] + ["light"]
    return {"gap": 40, "every": every, "over": crates + drops + jar, "bare": crates + drops + jar, "least": {"light": 0.9},
            "out": {"lcm": L[:7], "dropVolumes": [f"1/{a}" for a in L[:7]], "lightInTheJar": round(math.fsum(1 / a for a in L), 6), "cratesSeenWhole": 5}}


if __name__ == "__main__":
    C.SKY = (0.95, 0.96, 0.90)
    hero.run(NAME, build, ((-0.45, -4.0, 1.95), (-0.45, 0.10, 0.62), 36, False), (-0.4, -0.5, 0.8))
