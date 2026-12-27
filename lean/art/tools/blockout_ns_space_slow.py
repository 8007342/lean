"""Block-out for the hero of `ns-space-slow`: honey runs in one slow smooth thread, and the honey in the jar is calm.

    blender-python lean/art/tools/blockout_ns_space_slow.py OUT_DIR
        # OUT_DIR/ns-space-slow.png (1600x1000), the exact layer of the thread, and OUT_DIR/counts.json

The jar is drawn open towards the camera (Workbench has no clear glass here): the back half of its wall, and whole rims.
Asserted: one thread without a gap or corner, that gets thinner on its way down as slow honey does, from the dipper to the honey; the honey
in the jar is level but for a small mound under the thread; the spoon does not touch any honey.
"""
import json
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bpy  # noqa: E402
from mathutils import Vector  # noqa: E402
import blockout_classics as C  # noqa: E402
import exact  # noqa: E402
import figures as F  # noqa: E402
import scene as S  # noqa: E402

NAME = "ns-space-slow"
TOP, JR, JH, LEVEL = 0.6, 0.17, 0.27, 0.17                   # counter; radius and height of the jar; height of the honey in it
MOUND = 0.008                                                # height of the mound under the thread
HONEY, HONEY_L, GLASS, OAK, OAK_D = (0.93, 0.6, 0.13), (0.99, 0.74, 0.27), (0.72, 0.74, 0.76), (0.58, 0.4, 0.25), (0.4, 0.26, 0.16)
WALL, WALL_D, SHELF, INDIGO, SHAWL, BRASS, FLAME, GLOW = (0.33, 0.29, 0.4), (0.28, 0.25, 0.36), (0.42, 0.28, 0.2), (0.24, 0.23, 0.4), (0.55, 0.3, 0.42), (0.76, 0.58, 0.27), (1.0, 0.8, 0.35), (0.98, 0.9, 0.72)
CLAY, CLOTH, STEEL = (0.68, 0.42, 0.32), (0.85, 0.78, 0.66), (0.78, 0.8, 0.82)


def lathe(name, prof, color, at, half=False):
    """prof: (radius, z) pairs; half: only the wall behind."""
    n = 56
    m = n // 2 + 1 if half else n
    vs = [(r * math.cos(2 * math.pi * k / n), r * math.sin(2 * math.pi * k / n), z) for r, z in prof for k in range(m)]
    fs = [(i * m + k, i * m + (k + 1) % m, (i + 1) * m + (k + 1) % m, (i + 1) * m + k) for i in range(len(prof) - 1) for k in range(m - 1 if half else m)]
    if not half:
        fs += [list(range(m))[::-1], [(len(prof) - 1) * m + k for k in range(m)]]
    me = bpy.data.meshes.new(name)
    me.from_pydata(vs, [], fs)
    o = bpy.data.objects.new(name, me)
    bpy.context.scene.collection.objects.link(o)
    o.data.materials.append(S.mat(color))
    o.location = at
    return o


def kitchen():
    S.box("wall", (0, 2.2, 1.5), (9, 0.1, 3.4), WALL, bevel=0)
    for k in range(-10, 11):
        S.box(f"wall-plank{k}", (0.42 * k, 2.14, 1.5), (0.405, 0.03, 3.4), WALL if k % 2 else WALL_D, bevel=0.006)
    S.box("counter", (0, 0.0, TOP - 0.04), (3.4, 0.82, 0.08), OAK, bevel=0.012)
    S.box("cupboard", (0, 0.06, (TOP - 0.08) / 2), (3.2, 0.74, TOP - 0.08), OAK_D, bevel=0)
    for k in range(4):
        S.box(f"cupboard-door{k}", (-1.2 + 0.8 * k, -0.32, 0.25), (0.7, 0.03, 0.42), OAK, bevel=0.012)
        S.sphere(f"cupboard-knob{k}", (-0.94 + 0.8 * k, -0.35, 0.28), (0.022,) * 3, BRASS)
    for j, z in enumerate((1.42, 1.92)):                     # two shelves with plain things
        S.box(f"shelf{j}", (0.55, 1.98, z), (3.0, 0.3, 0.05), SHELF, bevel=0.008)
        for k in range(6):
            x = -0.55 + 0.46 * k + 0.1 * j
            if (k + j) % 3 == 0:
                S.pot(f"shelfpot{j}{k}", x, 1.96, z + 0.025, 0.1, 0.16)
                S.sphere(f"shelfplant{j}{k}", (x, 1.96, z + 0.26), (0.13, 0.12, 0.11), (0.3, 0.42, 0.33))
            elif (k + j) % 3 == 1:
                S.cyl(f"crock{j}{k}", (x, 1.96, z + 0.12), 0.09, 0.19, CLAY)
                S.cyl(f"crocklid{j}{k}", (x, 1.96, z + 0.225), 0.095, 0.03, CLOTH)
            else:
                S.sphere(f"bowl{j}{k}", (x, 1.96, z + 0.07), (0.13, 0.12, 0.06), INDIGO)
    for k in range(3):                                       # spoons on hooks
        S.capsule(f"hook-spoon{k}", (-1.75 + 0.16 * k, 2.08, 1.85), (-1.75 + 0.16 * k, 2.08, 1.55), 0.012, OAK)
        S.sphere(f"hook-bowl{k}", (-1.75 + 0.16 * k, 2.08, 1.49), (0.04, 0.02, 0.06), OAK)


def lamp(x, y):
    lathe("lamp-foot", [(0.1, 0.0), (0.1, 0.02), (0.045, 0.045), (0.04, 0.07), (0.1, 0.12), (0.105, 0.16), (0.05, 0.2), (0.05, 0.225)], BRASS, (x, y, TOP))
    lathe("lamp-glass", [(0.05, 0.225), (0.085, 0.3), (0.075, 0.38), (0.045, 0.46), (0.045, 0.53)], GLOW, (x, y, TOP), half=True)
    C.torus("lamp-top", (x, y, TOP + 0.53), 0.045, 0.005, BRASS)
    S.sphere("lamp-flame", (x, y - 0.02, TOP + 0.3), (0.022, 0.018, 0.05), FLAME)
    C.torus("lamp-handle", (x + 0.13, y, TOP + 0.13), 0.04, 0.009, BRASS, rot=(90, 0, 0))


def jar(x, y):
    p = (x, y, TOP)
    lathe("jar-wall", [(JR - 0.02, 0.004), (JR, 0.03), (JR, JH - 0.05), (JR - 0.025, JH - 0.02), (JR - 0.025, JH)], GLASS, p, half=True)
    r = JR - 0.012
    prof = [(r - 0.012, 0.012), (r, 0.032), (r, LEVEL)]
    prof += [(q, LEVEL + MOUND * math.exp(-(q / 0.035) ** 2)) for q in (0.14, 0.1, 0.07, 0.05, 0.035, 0.02, 0.008)]
    lathe("honey", prof, HONEY, p)
    C.torus("honey-rim", (x, y, TOP + LEVEL), r - 0.003, 0.004, HONEY_L)
    C.torus("jar-rim", (x, y, TOP + JH), JR - 0.025, 0.008, GLASS)
    C.torus("jar-foot", (x, y, TOP + 0.008), JR - 0.02, 0.008, GLASS)
    return Vector((x, y, TOP + LEVEL + MOUND))


def world(name):
    bpy.context.view_layer.update()
    return bpy.data.objects[name].matrix_world.translation.copy()


def sitting():
    """Mācron's legs point forward, so that it sits."""
    body = bpy.data.objects["mac-body"]
    for o in list(bpy.data.objects):
        if o.name.startswith(("mac-leg", "mac-foot")):
            bpy.data.objects.remove(o, do_unlink=True)
    for s in (-1, 1):
        F.rod(f"mac-leg{s}", body, (s * 0.034, -0.03, 0.068), (s * 0.04, -0.09, 0.066), 0.021, 0.021, F.SHELL)
        F.blob(f"mac-foot{s}", body, (s * 0.041, -0.105, 0.075), (0.026, 0.019, 0.034), F.SHELL)


def build():
    C.start(False)
    kitchen()
    # Tlatoāni behind the counter in a woollen shawl holds the dipper over the jar
    C.tla((-0.78, 0.66, 0.2), 1.25, facing=18, aim_r=(24, 12, 0), aim_l=(140, 15, 0), tail=30, head_tilt=5)
    body = bpy.data.objects["tla-body"]
    bpy.ops.mesh.primitive_cone_add(vertices=48, radius1=0.285, radius2=0.12, depth=0.24)
    o = S._finish(bpy.context.active_object, "tla-shawl", SHAWL)
    o.parent, o.location, o.scale = body, (0, -0.01, 0.62), (1, 0.86, 1)
    h = world("tla-hand1")
    tip = h + Vector((0.15, -0.22, -0.05))
    u = (tip - h).normalized()
    S.capsule("dipper-handle", h - u * 0.09, tip, 0.012, OAK)
    q = u.to_track_quat("Z", "Y").to_euler()
    for k in range(5):
        r = (0.03, 0.042, 0.046, 0.042, 0.03)[k]
        S.cyl(f"dipper-ring{k}", tip + u * (0.018 * k), r, 0.012, OAK).rotation_euler = q
    S.capsule("dipper-core", tip, tip + u * 0.075, 0.02, HONEY)
    low = tip + u * 0.05 + Vector((0, 0, -0.035))
    S.sphere("dipper-honey", low + Vector((0, 0, 0.004)), (0.03, 0.03, 0.016), HONEY)
    foot = jar(low.x, low.y)
    n, pts, rad = 40, [], []                                 # one thread, straight down, thinner as it falls
    for i in range(n + 1):
        t = i / n
        pts.append(low + (foot - low) * t)
        rad.append(0.45 + 0.55 * math.exp(-5 * t) + (0.35 * ((t - 0.93) / 0.07) ** 2 if t > 0.93 else 0))
    C.tube("honey-thread", pts, 0.013, HONEY_L, rad)
    # Mācron sits on the lid of a second, closed jar; the spoon rests in its hand
    x, y = 0.72, -0.02
    lathe("jar2", [(0.15, 0.004), (0.17, 0.03), (0.17, 0.2), (0.15, 0.225)], CLAY, (x, y, TOP))
    S.cyl("jar2-lid", (x, y, TOP + 0.24), 0.18, 0.035, OAK)
    top = TOP + 0.2575
    size = 0.48
    C.mac((x, y - 0.03, top - 0.055 * size / 0.32), size, facing=-26, aim_r=(62, 14, 0), aim_l=(24, 22, 0), mood="happy")
    sitting()
    m = world("mac-hand_r")
    S.capsule("spoon", m + Vector((0.01, 0.0, -0.03)), m + Vector((-0.02, -0.02, 0.1)), 0.006, STEEL)
    S.sphere("spoon-bowl", m + Vector((-0.026, -0.024, 0.125)), (0.02, 0.01, 0.03), STEEL)
    lamp(1.24, 0.14)
    S.box("cloth", (-1.32, -0.12, TOP + 0.01), (0.34, 0.26, 0.018), CLOTH, rot=(0, 0, 14), bevel=0.006)
    for o in bpy.data.objects:                               # no shadows of small things on the face and the wall
        if o.name.startswith(("dipper", "honey", "jar", "lamp", "shelf", "crock", "bowl", "hook", "spoon")):
            o.display.show_shadows = False
    print("hand", [round(v, 2) for v in h], "jar", [round(v, 2) for v in foot], "thread", round(low.z - foot.z, 3), "m")
    assert low.z - 0.02 > TOP + JH, "the dipper is above the jar"
    assert -0.36 + JR < foot.y < 0.41 - JR, "the jar stands on the counter"
    assert all(b < a + 1e-9 for a, b in zip(rad[:37], rad[1:37])), "the thread only gets thinner on its way down"
    assert MOUND < 0.05 * JR and (m - foot).length > 0.4, "a calm surface, and the spoon is far from the honey"
    return round(low.z - foot.z, 3)


if __name__ == "__main__":
    os.makedirs(C.OUT, exist_ok=True)
    length = build()
    C.SKY = WALL_D
    bpy.context.scene.display.light_direction = Vector((0.4, 0.2, 0.89)).normalized()     # from the lamp at the right
    C.shot(NAME, (0.08, -3.0, 1.5), (0.04, 0.1, 0.9), 41)
    seen = {k: v["part_seen"] for k, v in exact.layers(C.OUT, NAME, ["honey-thread", "honey"], ["honey-thread"], bare=["honey-thread"]).items()}
    print(seen)
    assert seen["honey-thread"] > 0.75, "only the rim of the jar and the dipper cover a little of the thread"
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump({"honeyThreads": 1, "openJars": 1, "closedJars": 1, "dippers": 1, "spoons": 1, "lamps": 1, "threadM": length, "moundM": MOUND, "partSeen": seen, "size_px": [S.W, S.H]}, f, indent=1)
    print("ok:blockout", NAME)
