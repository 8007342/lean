"""Block-out for scene 1 of `ns-plane-global`: a comb with five teeth left, and a tray with five broad waves.

    blender-python lean/art/tools/blockout_ns_plane_global_scene_1.py OUT_DIR

The water is one computed wave with five full periods along the tray. Asserted: five crests; five uncovered teeth, equal and evenly spaced as
the waves; the fine teeth are all under the cloth; the water is shallow.
"""
import json
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bpy  # noqa: E402
from mathutils import Vector  # noqa: E402
import blockout_classics as C  # noqa: E402
import blockout_ns_plane_global as P  # noqa: E402  (workshop and colours of the hero)
import courtyard as Y  # noqa: E402
import exact  # noqa: E402
import scene as S  # noqa: E402

NAME = "ns-plane-global-scene-1"
TOP, LONG, WIDE, DEPTH = 0.42, 2.1, 0.62, 0.045              # table; tray: length, width; depth of the water
WAVES, CLOTH, CLOTH_D, WOOD, WOOD_D, LIGHT = 5, (0.95, 0.74, 0.36), (0.84, 0.6, 0.26), (0.6, 0.4, 0.23), (0.45, 0.29, 0.16), (1.0, 0.88, 0.64)


def tray(height, y0, front=True):
    """A flat copper tray on the table, with water of the given height(s), s in 0..1 along it. Returns the names of its parts."""
    z = TOP + 0.02
    S.box("tray-bed", (0, y0, TOP + 0.01), (LONG + 0.08, WIDE + 0.08, 0.02), P.COPPER_D, bevel=0.004)
    names = ["tray-bed"]
    for s in (-1, 1):
        S.box(f"tray-end{s}", (s * (LONG / 2 + 0.025), y0, TOP + 0.05), (0.05, WIDE + 0.1, 0.1), P.COPPER, bevel=0.01)
        names.append(f"tray-end{s}")
        if s == 1 or front:
            S.box(f"tray-side{s}", (0, y0 + s * (WIDE / 2 + 0.025), TOP + 0.05), (LONG, 0.05, 0.1), P.COPPER, bevel=0.01)
            names.append(f"tray-side{s}")
    n, steps, groups, vs = 500, 14, {}, []
    tones = (P.RIPPLE_D, P.RIPPLE, P.RIPPLE_L)
    for i in range(n + 1):
        x = LONG * (i / n - 0.5)
        vs += [(x, y0 - WIDE / 2, z + DEPTH + height(i / n)), (x, y0 + WIDE / 2, z + DEPTH + height(i / n))]
    for i in range(n):
        slope = (height((i + 1) / n) - height(i / n)) * n / LONG
        t = round((1 - math.tanh(2.2 * slope)) / 2 * steps) / steps * 2
        a, b, f = (tones[0], tones[1], t) if t <= 1 else (tones[1], tones[2], t - 1)
        groups.setdefault(tuple(round(p + (q - p) * f, 4) for p, q in zip(a, b)), []).append((2 * i, 2 * i + 2, 2 * i + 3, 2 * i + 1))
    me = bpy.data.meshes.new("water")
    me.from_pydata(vs, [], [f for faces in groups.values() for f in faces])
    for c in groups:
        me.materials.append(S.mat(c))
    me.polygons.foreach_set("material_index", [k for k, faces in enumerate(groups.values()) for _ in faces])
    bpy.context.scene.collection.objects.link(bpy.data.objects.new("water", me))
    for s in (-1, 1):
        C.tube(f"water-edge{s}", [(LONG * (i / 100 - 0.5), y0 + s * (WIDE / 2 - 0.003), z + DEPTH + 0.002 + height(i / 100)) for i in range(101)], 0.004, P.EDGE)
    return names + ["water", "water-edge-1", "water-edge1"]


def comb(mid):
    """Five wide teeth stay open; a cloth hangs over the part with the fine ones."""
    names, gap = ["c-back"], 0.075
    S.box("c-back", mid, (0.78, 0.035, 0.09), WOOD_D, bevel=0.012)
    wide, fine = [], []
    for k in range(WAVES):
        x = -0.345 + gap * k
        o = S.box(f"c-wide{k}", mid + Vector((x, 0, -0.115)), (0.036, 0.024, 0.15), WOOD, bevel=0.004)
        wide.append(x)
        names.append(o.name)
    for k in range(12):
        x = 0.03 + 0.029 * k
        S.box(f"c-fine{k}", mid + Vector((x, 0, -0.105)), (0.01, 0.018, 0.13), WOOD, bevel=0.001)
        fine.append(x)
        names.append(f"c-fine{k}")
    x0, x1 = 0.0, 0.4
    for s, y in (("front", -0.03), ("behind", 0.03)):
        pts = [mid + Vector((x0 + (x1 - x0) * i / 24, y - 0.006 * math.sin(i * 1.3), 0)) for i in range(25)]
        low = [p + Vector((0, 0, -0.215 - 0.008 * math.sin(0.9 * i))) for i, p in enumerate(pts)]
        me = bpy.data.meshes.new(f"c-cloth-{s}")
        me.from_pydata([p + Vector((0, 0, 0.052)) for p in pts] + low, [], [(i, i + 1, 26 + i, 25 + i) for i in range(24)])
        me.materials.append(S.mat(CLOTH))
        o = bpy.data.objects.new(f"c-cloth-{s}", me)
        bpy.context.scene.collection.objects.link(o)
        names.append(o.name)
    S.box("c-cloth-top", mid + Vector(((x0 + x1) / 2, 0, 0.053)), (x1 - x0, 0.066, 0.008), CLOTH, bevel=0.002)
    S.box("c-cloth-hem", mid + Vector(((x0 + x1) / 2, -0.04, -0.17)), (x1 - x0, 0.004, 0.014), CLOTH_D, bevel=0)
    assert max(wide) + 0.018 < x0 and x0 < min(fine) and max(fine) < x1 and len(wide) == WAVES, "five teeth are open, all others are covered"
    return names + ["c-cloth-top", "c-cloth-hem"]


def comb_on_its_stand(mid):
    """The comb lies on two forked posts at the back of the table, so that no hand is needed."""
    names = comb(mid)
    for s in (-1, 1):
        x = mid.x + s * 0.42
        S.cyl(f"c-foot{s}", (x, mid.y, TOP + 0.01), 0.05, 0.02, WOOD_D)
        S.capsule(f"c-post{s}", (x, mid.y, TOP + 0.02), (x, mid.y, mid.z + 0.06), 0.014, WOOD_D)
        S.capsule(f"c-peg{s}", (x, mid.y, mid.z), (x - s * 0.05, mid.y, mid.z), 0.014, WOOD_D)
        names += [f"c-foot{s}", f"c-post{s}", f"c-peg{s}"]
    return names


def world(name):
    bpy.context.view_layer.update()
    return bpy.data.objects[name].matrix_world.translation.copy()


def workshop():
    C.start(False)
    P.EVENING = LIGHT
    P.room()
    for o in list(bpy.data.objects):
        if o.name.startswith(("floorpot", "basket")):
            bpy.data.objects.remove(o, do_unlink=True)
    S.bench(TOP, (3.2, 1.05), y=-0.1)


def build():
    workshop()
    wave = lambda s: 0.021 * math.sin(2 * math.pi * WAVES * s)
    h = [wave(i / 1000) for i in range(1001)]
    crests = sum(h[i - 1] < h[i] >= h[i + 1] for i in range(1, 1000))
    assert crests == WAVES and max(h) < DEPTH / 2, "five broad waves in shallow water"
    over = tray(wave, -0.2)
    C.tla((0.6, 1.8, 0), 1.2, facing=-6, aim_r=(24, 12, 0), aim_l=(24, 12, 0), tail=58)
    Y.tail_out(1, 1.4)
    over += comb_on_its_stand(Vector((-0.55, 0.31, TOP + 0.33)))
    C.mac((1.46, 0.3, TOP), 0.44, facing=-34, aim_r=(24, 18, 0), aim_l=(24, 18, 0), mood="curious")
    for o in bpy.data.objects:
        if o.name.startswith(("c-", "water", "tray", "shelf", "pot")):
            o.display.show_shadows = False
    return over, crests


if __name__ == "__main__":
    S.W, S.H = 1200, 750
    os.makedirs(C.OUT, exist_ok=True)
    over, crests = build()
    C.SKY = LIGHT
    bpy.context.scene.display.light_direction = Vector((0.25, 0.15, 0.95)).normalized()
    C.shot(NAME, (0.0, -2.9, 2.1), (0.0, 0.1, 0.68), 38)
    things = ["water"] + [f"c-wide{k}" for k in range(WAVES)] + [f"c-fine{k}" for k in range(12)]
    seen = {k: v["part_seen"] for k, v in exact.layers(C.OUT, NAME, things, over, bare=over).items()}
    print(seen)
    assert min(seen[f"c-wide{k}"] for k in range(WAVES)) > 0.6 and max(seen[f"c-fine{k}"] for k in range(12)) == 0, "five teeth are seen, no fine one"
    gap = exact.apart(C.OUT, NAME)
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump({"waves": crests, "openTeeth": WAVES, "coveredTeeth": 12, "trays": 1, "combs": 1, "partSeen": seen, "gapToTheFriends_px": gap, "size_px": [S.W, S.H]}, f, indent=1)
    print("ok:blockout", NAME)
