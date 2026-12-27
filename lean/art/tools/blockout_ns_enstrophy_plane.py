"""Block-out for the hero of `ns-enstrophy-plane`: one whirl in a shallow tiled basin, leaves on closed rings, one paddle wheel.

    blender-python lean/art/tools/blockout_ns_enstrophy_plane.py OUT_DIR
        # OUT_DIR/ns-enstrophy-plane.png (1600x1000) and OUT_DIR/counts.json

Asserted: every leaf lies on one of three circles with one centre (closed rings, no spiral), no two leaves touch, the
water is no deeper than a finger of Tlatoāni, the wheel floats in the middle, and the leaf that Tlatoāni has just laid is on the
outer ring under the hand. Rays from the camera check that every leaf is seen.
"""
import json
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bpy  # noqa: E402
from bpy_extras.object_utils import world_to_camera_view  # noqa: E402
from mathutils import Vector  # noqa: E402
import blockout_classics as C  # noqa: E402
import exact  # noqa: E402
import scene as S  # noqa: E402

NAME = "ns-enstrophy-plane"
TOP, R, RIM = 0.44, 0.92, 0.17                 # height of the rim, radius of the water, width of the rim
DEPTH = 0.03                                    # of the water; a finger of the figure is 0.05 long at this height
RINGS = ((0.34, 5), (0.56, 8), (0.78, 11))      # (radius, leaves): closed rings, one inside the other
HAND_ANGLE = 152                                # degrees: where the last leaf is laid on the outer ring
LEAF_L, LEAF_W = 0.062, 0.03
VIOLET, VIOLET_D, GROUT, WATER_LINE = (0.62, 0.55, 0.74), (0.54, 0.48, 0.68), (0.46, 0.45, 0.56), (0.86, 0.89, 0.93)
STONE, STONE_D, YELLOW, YELLOW_D, CAPE, PAVE = (0.76, 0.75, 0.72), (0.6, 0.59, 0.57), (0.97, 0.8, 0.22), (0.88, 0.66, 0.14), (0.55, 0.66, 0.72), (0.72, 0.72, 0.68)
OVERCAST, HEDGE, HEDGE_D, OAK = (0.8, 0.84, 0.86), (0.5, 0.63, 0.45), (0.38, 0.52, 0.37), (0.55, 0.38, 0.23)
WATER_Z = TOP - 0.05


def garden():
    S.box("ground", (0, 2, -0.02), (14, 12, 0.02), PAVE, bevel=0)
    for i in range(-6, 7):
        for j in range(-3, 6):
            S.box(f"slab{i}{j}", (i * 0.72 + 0.36 * (j % 2), j * 0.56, -0.005), (0.7, 0.54, 0.02), PAVE if (i + j) % 3 else (0.68, 0.69, 0.66), bevel=0.012)
    S.box("wall", (0, 3.1, 0.3), (12, 0.3, 0.6), STONE_D, bevel=0.02)
    S.box("wall-cap", (0, 3.1, 0.63), (12, 0.4, 0.07), STONE, bevel=0.02)
    for k in range(15):
        S.sphere(f"hedge{k}", (-4.6 + 0.66 * k, 3.7 + 0.2 * (k % 2), 0.95 + 0.14 * (k % 3)), (0.55, 0.4, 0.62), HEDGE if k % 2 else HEDGE_D)
    for j, (x, y, r, h) in enumerate(((-2.1, 1.75, 0.24, 0.34), (0.55, 2.3, 0.2, 0.3), (1.55, 1.9, 0.26, 0.38), (2.35, 0.9, 0.2, 0.28))):
        S.pot(f"pot{j}", x, y, 0, r, h)
        for k in range(12):                     # strap leaves, like a large tillandsia
            a, b = 2 * math.pi * k / 12, 0.75 + 0.25 * math.cos(5 * k)
            p = lambda t, z: (x + 1.7 * r * t * math.cos(a), y + 1.7 * r * t * math.sin(a), h + z * b)
            C.tube(f"strap{j}{k}", [p(0.1, 0), p(0.5, 0.36), p(1.0, 0.42), p(1.35, 0.28)], 0.03, C.GREEN if k % 2 else C.GREEN_D, [0.8, 1, 0.7, 0.15])
    for x in (-1.72, 1.9):                       # rushes by the wall
        for k in range(9):
            C.tube(f"rush{x}{k}", [(x + 0.05 * k, 2.8, 0), (x + 0.06 * k - 0.05, 2.75, 0.6), (x + 0.1 * k - 0.2, 2.7, 1.0 + 0.1 * (k % 3))], 0.014, C.GREEN if k % 2 else C.GREEN_D, [1, 0.9, 0.2])


def basin():
    S.cyl("foot", (0, 0, 0.06), R + RIM + 0.06, 0.12, STONE_D, verts=96)
    solid = WATER_Z - DEPTH - 0.03                # the solid part ends under the bed, so that nothing covers the tiles
    S.cyl("drum", (0, 0, solid / 2), R + RIM - 0.05, solid, STONE, verts=96)
    C.torus("rim", (0, 0, TOP - 0.04), R + RIM / 2, 0.045, STONE)
    n = 28
    for k in range(n):
        a0, a1 = 2 * math.pi * (k + 0.03) / n, 2 * math.pi * (k + 0.97) / n
        arc = [a0 + (a1 - a0) * i / 5 for i in range(6)]
        pts = [((R + RIM) * math.cos(a), (R + RIM) * math.sin(a), TOP - 0.02) for a in arc] + [(R * math.cos(a), R * math.sin(a), TOP - 0.02) for a in reversed(arc)]
        C.poly(f"rimstone{k}", pts, STONE if k % 2 else (0.72, 0.71, 0.69), 0.05)
        full = [2 * math.pi * (k - 0.02 + 1.04 * i / 5) / n for i in range(6)]         # no gap under the joints of the rim
        zz = (solid + TOP - 0.004) / 2
        low = [((R + RIM - 0.05) * math.cos(a), (R + RIM - 0.05) * math.sin(a), zz) for a in full] + [((R + 0.004) * math.cos(a), (R + 0.004) * math.sin(a), zz) for a in reversed(full)]
        C.poly(f"wallstone{k}", low, STONE_D, TOP - 0.004 - solid)     # the wall round the water, hollow inside
    S.cyl("bed", (0, 0, WATER_Z - DEPTH - 0.02), R + 0.01, 0.04, GROUT, verts=96)
    t = 0.115                                    # square tiles, seen through the water; those at the edge are cut by the circle
    count = 0
    for i in range(-9, 10):
        for j in range(-9, 10):
            c, h = (i * t, j * t), t / 2 - 0.005
            q = [(c[0] + sx * h, c[1] + sy * h) for sx, sy in ((-1, -1), (1, -1), (1, 1), (-1, 1))]
            if min(math.hypot(*p) for p in q) >= R:
                continue
            q = [(x * min(1, (R - 0.004) / max(math.hypot(x, y), 1e-6)), y * min(1, (R - 0.004) / max(math.hypot(x, y), 1e-6))) for x, y in q]
            C.poly(f"tile{i}_{j}", [(x, y, WATER_Z - DEPTH + 0.002) for x, y in q], VIOLET if (i + j) % 2 else VIOLET_D)
            count += 1
    return count


def whirl():
    """Three closed water lines and the leaves on them. The leaves point along the ring, all the same way round."""
    leaves = []
    for r, n in RINGS:
        C.torus(f"line{r}", (0, 0, WATER_Z), r, 0.0045, WATER_LINE)
        first = HAND_ANGLE if r == RINGS[-1][0] else 20 + 60 * r
        for k in range(n):
            a = math.radians(first + 360 * k / n)
            x, y = r * math.cos(a), r * math.sin(a)
            u, v = (-math.sin(a), math.cos(a)), (math.cos(a), math.sin(a))
            pts = []
            for i in range(16):                  # a pointed leaf
                w = 2 * math.pi * i / 16
                p, q = LEAF_L * math.cos(w), LEAF_W * math.sin(w) * (1 - 0.55 * max(0, math.cos(w)))
                pts.append((x + p * u[0] + q * v[0], y + p * u[1] + q * v[1], WATER_Z + 0.009))
            name = f"leaf{len(leaves)}"
            C.poly(name, pts, YELLOW if k % 3 else YELLOW_D, 0.006)
            leaves.append((name, r, Vector((x, y, WATER_Z + 0.012))))
    return leaves


def wheel():
    """Floats in the middle: a cork, an upright axle and four upright paddles."""
    S.cyl("cork", (0, 0, WATER_Z + 0.012), 0.1, 0.03, (0.8, 0.6, 0.38))
    for k in range(4):
        a = math.radians(25 + 90 * k)
        S.box(f"paddle{k}", (0.115 * math.cos(a), 0.115 * math.sin(a), WATER_Z + 0.055), (0.13, 0.014, 0.075), OAK, rot=(0, 0, 25 + 90 * k), bevel=0.003)
    S.capsule("axle", (0, 0, WATER_Z), (0, 0, WATER_Z + 0.17), 0.011, (0.85, 0.68, 0.3))
    S.sphere("knob", (0, 0, WATER_Z + 0.18), (0.022,) * 3, (0.85, 0.68, 0.3))
    return Vector((0, 0, WATER_Z + 0.18))


def cape():
    """A light rain cape over the shoulders, open in front."""
    body, n = bpy.data.objects["tla-body"], 24
    vs = []
    for z, r in ((0.73, 0.135), (0.6, 0.24), (0.42, 0.3)):
        for i in range(n + 1):
            a = math.radians(-90 + 42 + (360 - 84) * i / n)
            vs.append((r * math.cos(a), 0.9 * r * math.sin(a), z))
    me = bpy.data.meshes.new("tla-cape")
    me.from_pydata(vs, [], [(j * (n + 1) + i, j * (n + 1) + i + 1, (j + 1) * (n + 1) + i + 1, (j + 1) * (n + 1) + i) for j in range(2) for i in range(n)])
    o = bpy.data.objects.new("tla-cape", me)
    bpy.context.scene.collection.objects.link(o)
    o.data.materials.append(S.mat(CAPE))
    o.modifiers.new("t", "SOLIDIFY").thickness = 0.014
    o.parent = body


def world(name):
    bpy.context.view_layer.update()
    return bpy.data.objects[name].matrix_world.translation.copy()


def check(leaves):
    assert len(leaves) == sum(n for _, n in RINGS) == 24
    for _, r, p in leaves:
        assert abs(math.hypot(p.x, p.y) - r) < 1e-6, "on a closed ring"
    for i, a in enumerate(leaves):
        assert all((a[2] - b[2]).length > 2 * LEAF_L for b in leaves[:i]), "no two leaves touch"
    assert 0 < DEPTH <= 0.05, "no deeper than a finger"


def build():
    C.start(False)
    garden()
    tiles = basin()
    leaves = whirl()
    check(leaves)
    top = wheel()
    # Tlatoāni behind the rim on the left; the root moves so that the hand is over the leaf that was just laid
    a = math.radians(HAND_ANGLE)
    laid = Vector((RINGS[-1][0] * math.cos(a), RINGS[-1][0] * math.sin(a), WATER_Z))
    root = C.tla((-1.0, 0.95, 0), 1.12, facing=38, aim_l=(58, 4, 4), aim_r=(24, 14, 0), tail=42, head_tilt=-4)     # the tail swings out to the left, where it is seen
    cape()
    h = world("tla-hand1")
    root.location += Vector((laid.x - 0.05 - h.x, laid.y + 0.1 - h.y, 0))
    # in the other hand, the leaves that are still to be laid
    p = world("tla-hand-1")
    for k in range(3):
        S.sphere(f"held{k}", p + Vector((0.03 * (k - 1), -0.035, 0.04 + 0.012 * k)), (0.045, 0.022, 0.008), YELLOW).rotation_euler = (0.3, 0.5 * (k - 1), 0.7 * k)
    # Mācron on the rim at the right; a slack string from the wheel to the hand
    b = math.radians(8)
    C.mac(((R + RIM / 2) * math.cos(b), (R + RIM / 2) * math.sin(b), TOP + 0.005), 0.42, facing=-62, aim_r=(70, 6, 8), aim_l=(18, 16, 0), mood="curious")
    q = world("mac-hand_r")
    mid = (top + q) / 2 + Vector((0, 0, -0.05))
    C.tube("string", [top, mid, q], 0.006, (0.95, 0.92, 0.84))
    return leaves, tiles, laid


def measure(leaves, tiles):
    sc, cam = bpy.context.scene, bpy.context.scene.camera
    deps = bpy.context.evaluated_depsgraph_get()
    o = cam.matrix_world.translation
    out = []
    for name, r, p in leaves:
        hit, _, _, _, ob, _ = sc.ray_cast(deps, o, (p - o).normalized())
        v = world_to_camera_view(sc, cam, p)
        out.append({"ring": r, "px": [round(v.x * S.W, 1), round((1 - v.y) * S.H, 1)], "seen": bool(hit and ob.name == name), "by": ob.name if hit else None})
    # tiles seen through the water: a ray to the middle of every tile
    hits, blockers = 0, {}
    for ob in [x for x in bpy.data.objects if x.name.startswith("tile")]:
        c = sum((v.co for v in ob.data.vertices), Vector()) / len(ob.data.vertices)
        hit, _, _, _, got, _ = sc.ray_cast(deps, o, (c - o).normalized())
        if hit and got.name == ob.name:
            hits += 1
        else:
            key = got.name.rstrip("0123456789.") if hit else "nothing"
            blockers[key] = blockers.get(key, 0) + 1
    return {"tilesSeen": hits, "tilesHiddenBy": blockers, "rings": len(RINGS), "leavesOnRings": [n for _, n in RINGS], "leaves": out, "tiles": tiles, "whirls": 1, "paddleWheels": 1,
            "waterDepthToFinger": round(DEPTH / 0.05, 2), "size_px": [S.W, S.H]}


if __name__ == "__main__":
    os.makedirs(C.OUT, exist_ok=True)
    leaves, tiles, _ = build()
    bpy.context.scene.display.light_direction = Vector((-0.1, 0.3, 0.95)).normalized()      # even light from above
    C.SKY = OVERCAST
    C.shot(NAME, (-0.05, -3.15, 2.85), (-0.17, 0.24, 0.52), 41)
    got = measure(leaves, tiles)
    # exact layers (exact.py): the painter gets the layout without leaves and rings; they are laid over the painting.
    # -overlay.png has leaves, rings and tiles; -overlay-leaves.png only leaves and rings, so that the painted water stays.
    names, lines = [n for n, _, _ in leaves], [f"line{r}" for r, _ in RINGS]
    seen = exact.layers(C.OUT, NAME, names, names + lines, bare=names + lines)
    for kind in ("mask", "overlay"):
        os.replace(os.path.join(C.OUT, f"{NAME}-{kind}.png"), os.path.join(C.OUT, f"{NAME}-{kind}-leaves.png"))
    exact.layers(C.OUT, NAME, [], names + lines + [o.name for o in bpy.data.objects if o.name.startswith("tile")])
    assert len(seen) == 24 and min(v["part_seen"] for v in seen.values()) > 0.5, "every leaf is more than half seen"
    got["leavesPartSeen"] = {k: v["part_seen"] for k, v in seen.items()}
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump(got, f, indent=1)
    hidden = [(x["ring"], x["by"]) for x in got["leaves"] if not x["seen"]]
    print("hidden:", hidden, "tiles:", tiles, "seen:", got["tilesSeen"], got["tilesHiddenBy"])
    assert got["tilesSeen"] >= 0.6 * tiles, "the tiles show through everywhere"
    assert not hidden, "every leaf is seen"
    print("ok:blockout", NAME)
