"""Block-out for scene 1 of `ns-mirror-walls`: two channels with rows of petals. At the left the edge lets the water slide, at the right it holds it.

    blender-python lean/art/tools/blockout_ns_mirror_walls_scene_1.py OUT_DIR

All petals start on straight rows and drift for the same time. The speed across the channel is the same everywhere at the left, and a
parabola that is 0 at the edge at the right. Asserted: at the left the edge petals are level with their neighbours, at the right behind.
"""
import json
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bpy  # noqa: E402
from mathutils import Vector  # noqa: E402
import blockout_classics as C  # noqa: E402
import blockout_ns_mirror_walls as H  # noqa: E402  (the hero: its court, colours and petals)
import courtyard as yard  # noqa: E402
import exact  # noqa: E402
import scene as S  # noqa: E402

NAME = "ns-mirror-walls-scene-1"
HALF, Y0, Y1, X = 0.42, -0.95, 1.0, {"slide": -0.62, "hold": 0.62}      # half width of a channel, its ends, the middles
STARTS, DRIFT, ACROSS = (-0.62, 0.12), 0.58, 9                          # the straight rows at the start; way in the middle; petals in a row


def speed(kind, s):
    """s from -1 to 1 across the channel."""
    return 1.0 if kind == "slide" else 1 - s * s


def court():
    for i in range(-9, 10):
        for j in range(-6, 8):
            x, y = 0.5 * i, 0.5 * j
            if abs(x) < 1.3 and Y0 - 0.2 < y < Y1 + 0.2:
                continue
            S.box(f"flag{i}_{j}", (x, y, -0.03), (0.49, 0.49, 0.05), H.SAND if (i + j) % 2 else H.SAND_L, bevel=0.006)
    S.box("under", (0, 1, -0.4), (12, 10, 0.2), H.SAND_D, bevel=0)
    mid, ln = (Y0 + Y1) / 2, Y1 - Y0
    for x in X.values():
        S.box(f"water{x}", (x, mid, H.WATER - 0.02), (2 * HALF, ln, 0.04), H.POOL, bevel=0)
    S.box("edge-smooth", (X["slide"] - HALF - 0.1, mid, -0.05), (0.2, ln, 0.18), H.SAND_L, bevel=0.012)
    S.box("edge-middle", (-0.1, mid, -0.05), (0.2, ln, 0.18), H.SAND_L, bevel=0.012)
    n = 0
    for x0 in (0.1, X["hold"] + HALF + 0.1):                 # rough stones, each a little different
        for k in range(13):
            y = Y0 + ln * (k + 0.5) / 13
            r = lambda j: ((n * 37 + j * 17) % 10) / 10 - 0.5
            S.box(f"rough{n}", (x0, y, -0.045 + 0.03 * r(1)), (0.2, ln / 13 - 0.012, 0.18 + 0.04 * r(2)), (0.6, 0.55, 0.48) if n % 3 else (0.52, 0.47, 0.41), rot=(4 * r(3), 6 * r(4), 5 * r(5)), bevel=0.02)
            n += 1
    for k, y in enumerate((Y0 - 0.1, Y1 + 0.1)):
        S.box(f"kerb{k}", (0, y, -0.04), (2 * (X["hold"] + HALF + 0.2), 0.2, 0.2), H.SAND_D, bevel=0.014)
    H_POTS = ((-1.95, 1.75), (1.95, 1.75))
    for j, (x, y) in enumerate(H_POTS):
        S.pot(f"pot{j}", x, y, 0, 0.2, 0.3)
        for k in range(12):
            a, b = 2 * math.pi * k / 12, 0.8 + 0.2 * math.cos(5 * k)
            p = lambda t, q: (x + 0.36 * t * math.cos(a), y + 0.36 * t * math.sin(a), 0.3 + q * b)
            C.tube(f"leaf{j}{k}", [p(0.1, 0), p(0.5, 0.3), p(1.0, 0.36), p(1.35, 0.24)], 0.024, H.GREEN if k % 2 else H.GREEN_D, [0.8, 1, 0.7, 0.15])
    for k in range(-3, 4):
        S.box(f"pier{k}", (1.25 * k + 0.625, 3.1, 0.75), (0.34, 0.4, 1.6), H.SAND, bevel=0.012)
    S.box("wall", (0, 3.4, 1.4), (12, 0.1, 3.0), H.SHADE, bevel=0)


def rows():
    over, ways = [], {}
    for kind, xm in X.items():
        for r, y0 in enumerate(STARTS):
            for k in range(ACROSS):
                s = 0.92 * (2 * k / (ACROSS - 1) - 1)
                x, way = xm + HALF * s, DRIFT * (speed(kind, s / 0.92))
                ways.setdefault(kind, []).append(way)
                name = f"{kind}{r}{k}"
                if way > 0.03:
                    C.tube(f"wake-{name}", [(x, y0 + way * (1 - i / 14), H.WATER + 0.002) for i in range(15)], 0.0065, H.WAKE, [1 - 0.055 * i for i in range(15)])
                    over.append(f"wake-{name}")
                over.append(H.petal(f"petal-{name}", x, y0 + way, 0.0, 1.0, 1))
    a, b = ways["slide"][:ACROSS], ways["hold"][:ACROSS]
    assert max(a) - min(a) < 1e-9, "at the left all petals are level"
    assert b[0] == b[-1] == 0 and all(q > p + 0.03 for p, q in zip(b[:ACROSS // 2], b[1:])), "at the right the edge petals have not moved, and each neighbour is farther on"
    return over


def build():
    C.start(False)
    court()
    over = rows()
    C.tla((-0.62, 1.42, 0), 1.08, facing=4, aim_r=(20, 12, 0), aim_l=(20, 12, 0), tail=58, head_tilt=4)
    yard.tail_out(-1)
    body = bpy.data.objects["tla-body"]
    bpy.ops.mesh.primitive_cone_add(vertices=48, radius1=0.285, radius2=0.14, depth=0.56)
    o = S._finish(bpy.context.active_object, "tla-cloak", H.GREEN)
    o.parent, o.location, o.scale = body, (0, 0.0, 0.46), (1, 0.87, 1)
    for o in list(bpy.data.objects):
        if o.name.startswith(("tla-step", "tla-hem2")):
            bpy.data.objects.remove(o, do_unlink=True)
    C.mac((0.78, Y1 + 0.12, 0.06), 0.52, facing=-8, aim_r=(20, 16, 0), aim_l=(20, 16, 0), mood="curious")
    for o in bpy.data.objects:
        if o.name.startswith(("petal", "wake", "leaf", "pier")):
            o.display.show_shadows = False
    return over


if __name__ == "__main__":
    S.W, S.H = 1200, 750
    os.makedirs(C.OUT, exist_ok=True)
    over = build()
    C.SKY = H.SKY
    bpy.context.scene.display.light_direction = Vector((0.2, 0.2, 0.96)).normalized()
    C.shot(NAME, (0.0, -2.9, 2.7), (0.0, 0.5, 0.33), 34)
    petals = [k for k in over if k.startswith("petal")]
    seen = {k: v["part_seen"] for k, v in exact.layers(C.OUT, NAME, petals, over, bare=over).items()}
    print("petals", len(petals), "least seen", min(seen.values()))
    assert min(seen.values()) > 0.6
    gap = exact.apart(C.OUT, NAME)
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump({"channels": 2, "rowsInEach": len(STARTS), "petalsInARow": ACROSS, "left": "same speed everywhere", "right": "parabola, 0 at the edge", "leastSeen": min(seen.values()), "gapToTheFriends_px": gap, "size_px": [S.W, S.H]}, f, indent=1)
    print("ok:blockout", NAME)
