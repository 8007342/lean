"""Block-out for scene-1 of `zeta-zero-free-region`: three watering cans of different sizes are tipped together into one bowl.

    blender-python lean/art/tools/blockout_zeta_zero_free_region_scene_1.py OUT_DIR [--draft]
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
import figures as F  # noqa: E402
import hero  # noqa: E402
import scene as S  # noqa: E402


NAME, SIZES, PLANK = "zeta-zero-free-region-scene-1", (1.0, 0.72, 0.50), 0.78
TIN, WATER = ((0.46, 0.62, 0.58), (0.86, 0.72, 0.46), (0.78, 0.50, 0.46)), (0.62, 0.82, 0.90)


def can(name, x, s, color, tilt=38):
    """A watering can that leans to us. Returns the names and the point where the water leaves it."""
    root = F.empty(name + "-root", (x, 0.10 - 0.36 * (1 - s), PLANK + 0.012))
    root.rotation_euler = (math.radians(tilt), 0, 0)
    r, h = 0.19 * s, 0.38 * s

    def put(o, loc, rot=None):
        o.parent, o.location = root, loc
        if rot:
            o.rotation_euler = [math.radians(a) for a in rot]
        return o.name
    out = [put(S.cyl(name, (0, 0, 0), r, h, color), (0, r, h / 2)), put(S.cyl(name + "-in", (0, 0, 0), r * 0.88, 0.006, WATER), (0, r, h + 0.001)),
           put(C.torus(name + "-rim", (0, 0, 0), r * 0.95, 0.013, color), (0, r, h))]
    a, b = Vector((0, 0.01, 0.10 * s)), Vector((0, -0.21 * s, 0.40 * s))
    o = S.capsule(name + "-spout", a, b, 0.032 * s + 0.004, color)
    o.parent = root
    o2 = S.capsule(name + "-rose", b - (b - a).normalized() * 0.01, b + (b - a).normalized() * 0.03, 0.055 * s, color)
    o2.parent = root
    out += [o.name, o2.name]
    out.append(put(C.torus(name + "-handle", (0, 0, 0), 0.13 * s, 0.014, color, rot=(0, 90, 0)), (0, r, h + 0.03), (0, 90, 0)))
    bpy.context.view_layer.update()
    return out, root.matrix_world @ (b + (b - a).normalized() * 0.03), root.matrix_world @ Vector((0, r, h + 0.03 + 0.13 * s))


def build():
    assert all(a > 1.3 * b for a, b in zip(SIZES, SIZES[1:])), "three clearly different sizes"
    C.start(False)
    C.SKY = (0.95, 0.86, 0.87)
    S.box("grass", (0, 8, -0.15), (40, 30, 0.3), (0.60, 0.70, 0.50), bevel=0)
    for i in range(-7, 8):                                  # white flowers far behind, in the mist
        S.sphere(f"far{i}", (0.7 * i, 3.6 + 0.2 * (i % 3), 0.10), (0.42, 0.2, 0.22), (0.68, 0.77, 0.62))
        for k in range(3):
            S.sphere(f"farfl{i}{k}", (0.7 * i + 0.2 * (k - 1), 3.4, 0.24 + 0.05 * (k % 2)), (0.035, 0.02, 0.035), (0.99, 0.97, 0.96))
    xs, every, streams, handles = (-0.58, -0.04, 0.34), [], [], []
    S.box("plank", (-0.05, 0.16, PLANK - 0.03), (1.75, 0.58, 0.06), (0.62, 0.44, 0.28), bevel=0.01)
    for x in (-0.80, 0.70):
        S.box(f"trestle{x}", (x, 0.22, (PLANK - 0.06) / 2), (0.09, 0.40, PLANK - 0.06), (0.46, 0.32, 0.20), bevel=0.01)
    bowl, r = Vector((-0.08, -0.62, 0.0)), 0.80
    o = Y.lathe("bowl", (0, 0, 0), [(0.0, 0.0), (0.40, 0.0), (0.68, 0.12), (0.80, 0.30), (0.765, 0.30), (0.64, 0.135), (0.38, 0.03), (0.0, 0.03)], (0.80, 0.56, 0.40), 64)
    o.location, o.scale = bowl, (1, 0.62, 1)
    w = S.cyl("water", (0, 0, 0), 0.715, 0.006, WATER, verts=64)
    w.location, w.scale = bowl + Vector((0, 0, 0.20)), (1, 0.62, 1)
    for i, (x, s) in enumerate(zip(xs, SIZES)):
        names, mouth, top = can(f"can{i}", x, s, TIN[i])
        every += names
        handles.append(top)
        for k in range(3):                                  # thin streams from the rose down into the bowl
            a = mouth + Vector(((k - 1) * 0.028 * (0.6 + s), 0, 0))
            C.tube(f"stream{i}{k}", [a, a + Vector((0, -0.05, -0.12)), Vector((a.x, a.y - 0.085, 0.20))], 0.007, WATER)
            streams.append(f"stream{i}{k}")
        e = Vector((mouth.x - bowl.x, (mouth.y - 0.085 - bowl.y) / 0.62, 0))
        assert e.length < 0.66, ("the water falls into the bowl", i, e.length)
        C.torus(f"ripple{i}", (mouth.x, mouth.y - 0.085, 0.206), 0.06, 0.005, (0.90, 0.96, 0.98))
    y = max(p.y for p in handles) + 0.02
    z = max(p.z for p in handles)
    S.capsule("bar", (-0.80, y, z + 0.012), (0.62, y, z + 0.012), 0.014, (0.46, 0.32, 0.20))      # one bar tips all three
    for i, p in enumerate(handles):
        S.capsule(f"loop{i}", p, (p.x, y, z + 0.012), 0.008, (0.85, 0.76, 0.56))
    C.mac((0.76, 0.36, PLANK), 0.56, facing=-16, aim_r=(90, 10, 0), aim_l=(20, 14, 0))
    print("mac hand", Y.reach(-1, (0.58, y, z + 0.02), "mac"))
    C.tla((1.36, -0.30, 0), 1.10, facing=-28, tail=66)
    Y.look_down(4)
    every += ["bowl", "water"]
    return {"every": every, "over": every + streams, "bare": streams, "least": {n: 0.0 for n in every if n.endswith(("-in", "-rim", "-spout"))} | {f"can{i}": 0.3 for i in range(3)} | {"water": 0.4, "bowl": 0.5, "can0-handle": 0.5},
            "out": {"cans": 3, "sizes": SIZES, "bowls": 1, "waterInTheBowl": True}}


if __name__ == "__main__":
    hero.run(NAME, build, ((0.32, -4.4, 2.0), (0.32, 0.0, 0.66), 42), (-0.5, -0.4, 0.8), size=hero.SCENE)
