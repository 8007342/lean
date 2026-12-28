"""Block-out for scene 1 of `ns-energy-cancellation`: a balance over the stream, with the same petals in both pans.

    blender-python lean/art/tools/blockout_ns_energy_cancellation_scene_1.py OUT_DIR

Asserted: the beam is level; both pans hang at the same height and the same distance; each holds the same number of equal petals.
"""
import json
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bpy  # noqa: E402
from mathutils import Vector  # noqa: E402
import blockout_classics as C  # noqa: E402
import courtyard as yard  # noqa: E402
import exact  # noqa: E402
import scene as S  # noqa: E402

NAME = "ns-energy-cancellation-scene-1"
S.W, S.H = 1200, 750
ARM, DROP, PAN, PETALS = 0.6, 0.42, 0.17, 12                # half the beam, how far the pans hang down, radius of a pan, petals in each
WATER, WATER_L, GRASS, GRASS_D, LEAF, LEAF_D, BRASS, BRASS_D, PETAL, PETAL_D, OAK, OAK_D, SKY = (0.3, 0.5, 0.48), (0.36, 0.56, 0.53), (0.6, 0.72, 0.42), (0.52, 0.64, 0.36), (0.42, 0.58, 0.34), (0.34, 0.5, 0.29), (0.82, 0.63, 0.28), (0.6, 0.44, 0.18), (0.98, 0.72, 0.78), (0.94, 0.56, 0.66), (0.6, 0.42, 0.26), (0.42, 0.28, 0.17), (0.95, 0.94, 0.78)


def bank(name, near):
    """A grassy bank with a gently winding edge."""
    edge = lambda x: (-0.62 if near else 1.12) + 0.09 * math.sin(1.4 * x + (0.5 if near else 0))
    pts = [(x, edge(x), 0) for x in [-6 + 0.15 * i for i in range(81)]]
    C.poly(name, pts + ([(6, -5, 0), (-6, -5, 0)] if near else [(6, 14, 0), (-6, 14, 0)]), GRASS, 0.12)
    C.tube(name + "-edge", [(x, y, -0.01) for x, y, _ in pts], 0.035, GRASS_D)


def stream():
    S.box("water", (0, 0.2, -0.1), (14, 3.4, 0.04), WATER, bevel=0)
    bank("bank-far", False)
    bank("bank-near", True)
    for j, (x, y, r) in enumerate(((-2.6, 3.4, 0.7), (-1.3, 4.2, 0.8), (1.6, 4.0, 0.8), (2.9, 3.3, 0.7), (0.2, 5.4, 0.9), (4.2, 4.6, 1.0), (-4.2, 4.6, 1.0))):
        S.cyl(f"trunk{j}", (x, y, 0.7), 0.09, 1.4, OAK_D)
        for k, (dx, dz) in enumerate(((0, 0.35), (-0.6, 0), (0.62, 0.05))):
            S.sphere(f"tree{j}{k}", (x + dx * r, y - 0.1 * k, 1.5 + dz * r), (0.85 * r, 0.8 * r, 0.7 * r), LEAF if (j + k) % 2 else LEAF_D)
    for k in range(16):
        S.sphere(f"hedge{k}", (-9 + 1.25 * k, 8, 0.3), (0.95, 0.5, 0.75 + 0.15 * (k % 2)), LEAF_D if k % 2 else LEAF)
    for j, (x, y) in enumerate(((-1.6, -0.95), (1.5, -1.0), (1.9, 1.5), (-1.7, 1.6))):
        for k in range(9):
            a, h = 2 * math.pi * k / 9, 0.24 + 0.06 * (k % 3)
            C.tube(f"tuft{j}{k}", [(x, y, 0), (x + 0.1 * math.cos(a), y + 0.1 * math.sin(a), 0.7 * h), (x + 0.2 * math.cos(a), y + 0.2 * math.sin(a), h)], 0.014, LEAF if k % 2 else LEAF_D, [1, 0.8, 0.15])


def balance(hand):
    c = hand + Vector((0, -0.03, -0.13))                     # middle of the beam
    S.capsule("b-hook", hand + Vector((0, -0.03, 0.02)), c, 0.008, BRASS_D)
    S.sphere("b-pivot", c, (0.026,) * 3, BRASS_D)
    S.capsule("b-beam", c - Vector((ARM, 0, 0)), c + Vector((ARM, 0, 0)), 0.013, BRASS)
    over, load = ["b-hook", "b-pivot", "b-beam"], {}
    for s in (-1, 1):
        end = c + Vector((s * ARM, 0, 0))
        pan = end - Vector((0, 0, DROP))
        S.cyl(f"b-pan{s}", pan, PAN, 0.014, BRASS, verts=64)
        C.torus(f"b-rim{s}", pan + Vector((0, 0, 0.012)), PAN, 0.01, BRASS_D)
        over += [f"b-pan{s}", f"b-rim{s}"]
        for k in range(3):
            a = 2 * math.pi * k / 3 + math.pi / 2
            S.capsule(f"b-cord{s}{k}", end, pan + Vector((PAN * math.cos(a), PAN * math.sin(a), 0.012)), 0.0035, BRASS_D)
            over.append(f"b-cord{s}{k}")
        load[s] = []
        for k in range(PETALS):
            r, a = 0.8 * PAN * math.sqrt((k + 0.5) / PETALS), 2.39996 * k
            o = S.sphere(f"b-petal{s}{k}", pan + Vector((r * math.cos(a), r * math.sin(a), 0.026 + 0.022 * (1 - r / PAN))), (0.04, 0.028, 0.011), PETAL if k % 3 else PETAL_D)
            o.rotation_euler = (0, 0, a * 1.7)
            load[s].append(tuple(o.scale))
            over.append(o.name)
    bpy.context.view_layer.update()
    l, r = (bpy.data.objects[f"b-pan{s}"].matrix_world.translation for s in (-1, 1))
    assert abs(l.z - r.z) < 1e-6 and abs((c.x - l.x) - (r.x - c.x)) < 1e-6, "the beam is level"
    assert load[-1] == load[1] and len(load[1]) == PETALS, "the same petals in both pans"
    return over


def world(name):
    bpy.context.view_layer.update()
    return bpy.data.objects[name].matrix_world.translation.copy()


def build():
    C.start(False)
    stream()
    for k in range(6):                                       # a short plank jetty from the far bank; the pans hang beside it, over the water
        S.box(f"jetty{k}", (0.02, 0.62 + 0.13 * k, 0.0), (0.56, 0.12, 0.04), OAK, bevel=0.006)
    for s in (-1, 1):
        S.cyl(f"jetty-post{s}", (0.02 + s * 0.24, 0.6, -0.06), 0.03, 0.14, OAK_D)
    h = Vector((-0.13, 0.42, 0.72))                          # the hook; a post on the jetty holds it, no hand
    over = balance(h)
    S.capsule("b-post", (h.x, 0.62, 0.0), (h.x, 0.62, h.z + 0.06), 0.022, OAK_D)
    S.capsule("b-arm", (h.x, 0.62, h.z + 0.03), (h.x, h.y - 0.05, h.z + 0.03), 0.014, OAK_D)
    over += ["b-post", "b-arm"]
    C.tla((-1.45, 1.5, 0.0), 1.0, facing=24, aim_r=(20, 12, 0), aim_l=(20, 12, 0), tail=58)
    yard.tail_out(-1)
    C.mac((1.2, 1.34, 0.11), 0.62, facing=-40, aim_r=(20, 16, 0), aim_l=(20, 16, 0), mood="curious")
    m = world("mac-hand_r")
    S.capsule("paddle-stick", m + Vector((0.02, 0, 0.16)), m + Vector((-0.03, -0.02, -0.12)), 0.012, OAK)
    S.box("paddle", m + Vector((-0.035, -0.022, -0.155)), (0.08, 0.018, 0.1), OAK, bevel=0.006)
    print("hands", [round(v, 2) for v in h], [round(v, 2) for v in m])
    for o in bpy.data.objects:
        if o.name.startswith(("b-", "tree", "hedge", "tuft", "bank")):
            o.display.show_shadows = False
    return over


if __name__ == "__main__":
    os.makedirs(C.OUT, exist_ok=True)
    over = build()
    C.SKY = SKY
    bpy.context.scene.display.light_direction = Vector((-0.2, 0.2, 0.96)).normalized()
    C.shot(NAME, (-0.1, -3.2, 1.75), (-0.1, 0.6, 0.6), 38)
    things = ["b-beam", "b-pan-1", "b-pan1"] + [f"b-petal{s}{k}" for s in (-1, 1) for k in range(PETALS)]
    seen = {k: v["part_seen"] for k, v in exact.layers(C.OUT, NAME, things, over, bare=over).items()}
    least = min(v for k, v in seen.items() if "petal" in k)
    print("beam", seen["b-beam"], "least petal", least)
    gap = exact.apart(C.OUT, NAME)
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump({"balances": 1, "pans": 2, "petalsInEachPan": PETALS, "beam": "level", "leastPetalSeen": least, "gapToTheFriends_px": gap, "size_px": [S.W, S.H]}, f, indent=1)
    print("ok:blockout", NAME)
