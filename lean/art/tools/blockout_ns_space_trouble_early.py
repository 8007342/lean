"""Block-out for the hero of `ns-space-trouble-early`: a flat boat has just passed the post where the mist ends.

    blender-python lean/art/tools/blockout_ns_space_trouble_early.py OUT_DIR
        # OUT_DIR/ns-space-trouble-early.png (1600x1000) and OUT_DIR/counts.json

The mist is no object. It is a part of the exact layer: plain pale grey, thick at the left, thinner and thinner up to the post. The theorem does
not say that something is in it, and does not say that nothing is. Asserted: the mist hides the left edge and ends at the post; the boat is past the post; the water ahead is open up to the edge of the
picture; the pole lies across the boat and does not touch the water.
"""
import json
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bpy  # noqa: E402
from bpy_extras.object_utils import world_to_camera_view  # noqa: E402
from mathutils import Vector  # noqa: E402
import numpy as np  # noqa: E402
import blockout_classics as C  # noqa: E402
import courtyard as yard  # noqa: E402
import exact  # noqa: E402
import scene as S  # noqa: E402

NAME = "ns-space-trouble-early"
POST_X, NEAR_Y, FAR_Y, WATER = -0.72, -0.75, 1.15, -0.1      # the post; the two edges of the canal; the level of the water (the banks are at 0)
CAM = Vector((0.35, -3.3, 1.7))
BOAT, LEN, WID = Vector((0.6, 0.12, WATER)), 1.7, 0.74      # middle of the boat, length, width
SLATE, BANK, BANK_D, PATH, MIST = (0.5, 0.63, 0.7), (0.62, 0.7, 0.46), (0.53, 0.62, 0.4), (0.83, 0.77, 0.63), (0.92, 0.935, 0.94)
STONE, RED, WHITE, OAK, OAK_D, OAK_L, BRASS, CAPE = (0.72, 0.71, 0.67), (0.84, 0.24, 0.2), (0.97, 0.96, 0.93), (0.56, 0.39, 0.25), (0.4, 0.27, 0.17), (0.7, 0.52, 0.34), (0.84, 0.66, 0.28), (0.66, 0.74, 0.8)
TREE, TREE_D, SKY = (0.52, 0.66, 0.42), (0.43, 0.57, 0.37), (0.98, 0.93, 0.8)


def canal():
    S.box("water", (4, (NEAR_Y + FAR_Y) / 2, WATER - 0.02), (22, FAR_Y - NEAR_Y, 0.04), SLATE, bevel=0)
    S.box("bank-near", (4, NEAR_Y - 3, -0.2), (22, 6, 0.4), BANK, bevel=0)
    S.box("bank-far", (4, FAR_Y + 7, -0.2), (22, 14, 0.4), BANK, bevel=0)
    S.box("towpath", (4, FAR_Y + 0.75, 0.002), (22, 0.6, 0.006), PATH, bevel=0)
    for k in range(-8, 26):
        for n, y in enumerate((NEAR_Y - 0.09, FAR_Y + 0.09)):
            S.box(f"edge{n}{k}", (0.6 * k, y, -0.02), (0.585, 0.18, 0.1), STONE if (k + n) % 3 else (0.66, 0.66, 0.63), bevel=0.012)
    for j, (x, y, h, r) in enumerate(((1.0, 5.2, 1.3, 0.75), (2.6, 4.6, 1.5, 0.85), (4.4, 5.6, 1.5, 0.95), (6.4, 6.4, 1.6, 1.1), (0.2, 8.0, 1.6, 1.0), (2.4, 9.0, 1.8, 1.2), (5.0, 10, 1.8, 1.3))):
        S.cyl(f"trunk{j}", (x, y, h / 2), 0.08, h, OAK_D)
        for k, (dx, dz, f) in enumerate(((0, 0.3, 1.0), (-0.6, -0.05, 0.7), (0.62, 0.0, 0.72))):
            S.sphere(f"tree{j}{k}", (x + dx * r, y - 0.1 * k, h + dz * r), (f * r, f * r, 0.8 * f * r), TREE if (j + k) % 2 else TREE_D)
    for k in range(20):
        S.sphere(f"hill{k}", (-8 + 1.7 * k, 16, -0.1), (1.7, 0.8, 0.8 + 0.2 * (k % 2)), TREE_D if k % 2 else TREE)
    for j, (x, y) in enumerate(((1.55, -1.3), (-0.2, -1.55), (2.1, 2.5), (0.2, 2.6))):        # reeds and tufts on the banks
        for k in range(9):
            a, h = 2 * math.pi * k / 9, 0.26 + 0.06 * (k % 3)
            C.tube(f"tuft{j}{k}", [(x, y, 0), (x + 0.1 * math.cos(a), y + 0.1 * math.sin(a), 0.7 * h), (x + 0.22 * math.cos(a), y + 0.22 * math.sin(a), h)], 0.016, TREE if k % 2 else TREE_D, [1, 0.8, 0.15])


def mist(post_px):
    """How thick the mist is in each column of the picture: 1 at the left, then a slow change to 0 at the post. No line, no bulge, no shape."""
    x = np.arange(S.W) + 0.5
    t = np.clip((post_px - x) / (0.94 * post_px), 0, 1)
    a = t ** 3 * (t * (6 * t - 15) + 10)                     # this step has slope 0 and curvature 0 at both ends
    assert np.all(np.diff(a) <= 0) and np.abs(np.diff(a)).max() < 0.008, "the mist only gets thinner, and slowly"
    assert a[:round(0.12 * post_px)].min() > 0.99 and a[x > post_px].max() == 0, "nothing is seen at the left; the air is clear from the post on"
    return a


def lay_mist(post_px):
    """The exact layer: the mist, and the post at its edge. It is also laid over the grey render."""
    path = lambda k: os.path.join(C.OUT, f"{NAME}{k}.png")
    base, over = exact._pixels(path("")), exact._pixels(path("-overlay"))
    m, a = over[..., 3:], np.broadcast_to(mist(post_px)[None, :, None], (S.H, S.W, 1))
    grey = np.array(MIST, dtype=np.float32)
    full = base[..., :3] * (1 - a * (1 - m)) + grey * a * (1 - m)
    alpha = m + a * (1 - m)
    colour = np.where(alpha > 0, (over[..., :3] * m + grey * a * (1 - m)) / np.maximum(alpha, 1e-6), 0)
    exact._save(path(""), np.concatenate([full, np.ones_like(m)], 2))
    exact._save(path("-overlay"), np.concatenate([colour, alpha], 2))
    exact._save(path("-mask"), np.concatenate([alpha] * 3 + [np.ones_like(m)], 2))


def post():
    y = FAR_Y - 0.12
    for k in range(6):
        S.cyl(f"post{k}", (POST_X, y, WATER + 0.1 + 0.2 * k), 0.052, 0.2, RED if k % 2 else WHITE)
    S.sphere("post-top", (POST_X, y, WATER + 1.22), (0.065, 0.065, 0.05), RED)
    return Vector((POST_X, y, WATER))


def boat():
    """A flat punt: straight sides, a flat floor, two sloping ends."""
    x, y, z = BOAT
    side = [(-LEN / 2, 0.24), (LEN / 2, 0.24), (LEN / 2 - 0.28, -0.05), (-LEN / 2 + 0.28, -0.05)]
    for s in (-1, 1):
        C.poly(f"boat-side{s}", [(x + a, y + s * WID / 2, z + b) for a, b in side], OAK, 0.03)
    for s in (-1, 1):
        C.poly(f"boat-end{s}", [(x + s * LEN / 2, y - WID / 2, z + 0.24), (x + s * LEN / 2, y + WID / 2, z + 0.24), (x + s * (LEN / 2 - 0.28), y + WID / 2, z - 0.05), (x + s * (LEN / 2 - 0.28), y - WID / 2, z - 0.05)], OAK_D, 0.03)
        S.box(f"boat-rim-end{s}", (x + s * (LEN / 2 - 0.03), y, z + 0.25), (0.12, WID + 0.06, 0.035), OAK_L, bevel=0.008)
        S.box(f"boat-rim{s}", (x, y + s * WID / 2, z + 0.25), (LEN, 0.05, 0.035), OAK_L, bevel=0.008)
    S.box("boat-floor", (x, y, z + 0.06), (LEN - 0.45, WID - 0.03, 0.03), OAK_D, bevel=0)
    S.box("boat-seat", (x - 0.3, y + 0.05, z + 0.16), (0.32, WID - 0.06, 0.04), OAK_L, bevel=0.006)
    S.box("boat-bow", (x + LEN / 2 - 0.24, y, z + 0.23), (0.38, WID - 0.04, 0.03), OAK_L, bevel=0.006)


def world(name):
    bpy.context.view_layer.update()
    return bpy.data.objects[name].matrix_world.translation.copy()


def build():
    C.start(False)
    canal()
    p = post()
    boat()
    # Tlatoāni sits in the boat, looks ahead, the pole across the knees
    C.tla((BOAT.x - 0.3, BOAT.y + 0.06, WATER - 0.02), 1.08, facing=42, aim_r=(48, 4, 0), aim_l=(48, 4, 0), tail=20, head_turn=8)
    yard.tail_out(-1, lift=(34, 12, 28))                     # over the rim of the boat, so that one sees it
    for o in list(bpy.data.objects):
        if o.name.startswith(("tla-toe", "tla-foot", "tla-thigh")):
            bpy.data.objects.remove(o, do_unlink=True)
    body = bpy.data.objects["tla-body"]
    bpy.ops.mesh.primitive_cone_add(vertices=48, radius1=0.3, radius2=0.125, depth=0.36)       # a light rain cape
    o = S._finish(bpy.context.active_object, "tla-cape", CAPE)
    o.parent, o.location, o.scale = body, (0, 0.035, 0.56), (1, 0.86, 1)
    a, b = world("tla-hand-1"), world("tla-hand1")
    mid, u = (a + b) / 2, (b - a).normalized()
    u.z = 0
    u.normalize()
    ends = [mid - u * 0.62 + Vector((0, -0.02, 0.0)), mid + u * 0.72 + Vector((0, -0.02, 0.0))]
    S.capsule("pole", ends[0], ends[1], 0.017, OAK_L)
    # Mācron at the bow rings a small bell
    C.mac((BOAT.x + LEN / 2 - 0.24, BOAT.y, WATER + 0.245), 0.48, facing=22, aim_r=(20, 16, 0), aim_l=(112, 18, 0), mood="happy")
    h = world("mac-hand_l")
    S.capsule("bell-handle", h, h + Vector((0.0, 0, 0.05)), 0.008, OAK)
    bpy.ops.mesh.primitive_cone_add(vertices=40, radius1=0.05, radius2=0.018, depth=0.075, location=h + Vector((0, -0.005, -0.055)))
    S._finish(bpy.context.active_object, "bell", BRASS)
    S.sphere("bell-clapper", h + Vector((0, -0.005, -0.1)), (0.013,) * 3, OAK_D)
    for o in bpy.data.objects:
        if o.name.startswith(("post", "tuft", "tree", "hill", "pole", "bell")):
            o.display.show_shadows = False
    print("pole ends", [[round(v, 2) for v in e] for e in ends])
    assert min(e.z for e in ends) > WATER + 0.25, "the pole is not in the water"
    assert BOAT.x - LEN / 2 > POST_X + 0.1, "the boat has passed the post"
    return p


def measure(p):
    sc, cam = bpy.context.scene, bpy.context.scene.camera
    deps, o = bpy.context.evaluated_depsgraph_get(), cam.matrix_world.translation

    def view(q):
        v = world_to_camera_view(sc, cam, Vector(q))
        return v.x, 1 - v.y

    def hit(q):
        r = sc.ray_cast(deps, o, (Vector(q) - o).normalized())
        return r[4].name if r[0] else "sky"

    ahead = [hit((2.0 + 0.1 * k, y, WATER)) for k in range(30) for y in (-0.3, 0.2, 0.8) if view((2.0 + 0.1 * k, y, WATER))[0] < 1]
    assert ahead and all(n == "water" for n in ahead), f"open smooth water ahead of the boat: {set(ahead)}"
    assert view((9, 0.2, WATER))[0] > 1, "no end of the canal in the picture"
    posts = [hit((POST_X, p.y - 0.05, WATER + 0.12 + 0.2 * k)) for k in range(6)]
    print("post seen as", posts)
    assert sum(n.startswith("post") for n in posts) >= 5, "the post is seen"
    return {"posts": 1, "boats": 1, "poles": 1, "bells": 1, "px": {"post": [round(view(p)[0] * S.W), round(view(p)[1] * S.H)]}, "size_px": [S.W, S.H]}


if __name__ == "__main__":
    os.makedirs(C.OUT, exist_ok=True)
    p = build()
    C.SKY = SKY
    bpy.context.scene.display.light_direction = Vector((0.35, 0.3, 0.88)).normalized()      # low sun at the right
    C.shot(NAME, CAM, (0.33, 0.3, 0.52), 37)
    got = measure(p)
    parts = [f"post{k}" for k in range(6)] + ["post-top"]
    seen = {k: v["part_seen"] for k, v in exact.layers(C.OUT, NAME, parts, parts, bare=parts).items()}
    assert min(seen.values()) > 0.75, f"the whole post is seen: {seen}"
    got["gapToTheFriends_px"] = exact.apart(C.OUT, NAME)     # from the post; the mist ends there
    left_edge = got["px"]["post"][0]                    # the post itself stands in front of the mist
    lay_mist(left_edge)
    got["mistEndsAtPx"] = left_edge
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump(got, f, indent=1)
    print("ok:blockout", NAME)
