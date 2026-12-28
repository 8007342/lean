"""Block-out for scene 2 of `ns-plane-global`: a playing card that cannot stand in the flat water, and lies down.

    blender-python lean/art/tools/blockout_ns_plane_global_scene_2.py OUT_DIR

The front wall of the tray is a low pane, so that one sees how shallow the water is. Asserted: the card is more than eight times as long as
the water is deep; it lies level on the water, inside the tray.
"""
import json
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bpy  # noqa: E402
from mathutils import Vector  # noqa: E402
import blockout_classics as C  # noqa: E402
import blockout_ns_plane_global as P  # noqa: E402
import blockout_ns_plane_global_scene_1 as G  # noqa: E402  (its tray)
import courtyard as Y  # noqa: E402
import exact  # noqa: E402
import scene as S  # noqa: E402

NAME = "ns-plane-global-scene-2"
CARD_L, CARD_W, Y0 = 0.42, 0.29, -0.2
CREAM, TEAL, ROSE, PANE = (0.98, 0.95, 0.86), (0.15, 0.5, 0.48), (0.85, 0.35, 0.42), (0.8, 0.9, 0.92)


def card(c, turn):
    """A card with a plain border and one diamond: no letters, no digits. It lies level."""
    a = math.radians(turn)
    at = lambda x, y, z: (c.x + x * math.cos(a) - y * math.sin(a), c.y + x * math.sin(a) + y * math.cos(a), c.z + z)

    def sheet(name, l, w, r, z, colour, thick=0.0):
        pts = []
        for sx, sy, b in ((1, 1, 0), (-1, 1, 90), (-1, -1, 180), (1, -1, 270)):
            pts += [at(sx * (l / 2 - r) + r * math.cos(math.radians(b + 18 * i)), sy * (w / 2 - r) + r * math.sin(math.radians(b + 18 * i)), z) for i in range(6)]
        C.poly(name, pts, colour, thick)

    sheet("k-card", CARD_L, CARD_W, 0.03, 0.0, CREAM, 0.006)
    sheet("k-border", CARD_L - 0.05, CARD_W - 0.05, 0.016, 0.0045, TEAL)
    sheet("k-inner", CARD_L - 0.066, CARD_W - 0.066, 0.01, 0.006, CREAM)
    C.poly("k-diamond", [at(0.075, 0, 0.0075), at(0, 0.055, 0.0075), at(-0.075, 0, 0.0075), at(0, -0.055, 0.0075)], ROSE)
    assert len({round(at(x, y, 0)[2], 9) for x in (-1, 1) for y in (-1, 1)}) == 1, "the card lies level"
    return ["k-card", "k-border", "k-inner", "k-diamond"]


def build():
    G.workshop()
    over = G.tray(lambda s: 0.0035 * math.sin(2 * math.pi * 2 * s), Y0, front=False)
    z, y = G.TOP + 0.02, Y0 - G.WIDE / 2
    S.box("pane-water", (0, y - 0.004, z + G.DEPTH / 2 - 0.004), (G.LONG, 0.006, G.DEPTH - 0.006), P.RIPPLE_D, bevel=0)
    S.box("pane-top", (0, y - 0.006, TOP_EDGE), (G.LONG, 0.012, 0.01), PANE, bevel=0.002)
    S.box("pane-foot", (0, y - 0.012, G.TOP + 0.01), (G.LONG, 0.03, 0.02), P.COPPER, bevel=0.003)
    over += ["pane-water", "pane-top", "pane-foot"]
    c = Vector((0.36, Y0 + 0.02, z + G.DEPTH + 0.012))
    over += card(c, 14)
    assert CARD_L > 8 * G.DEPTH, "the water is far too shallow for the card to stand"
    assert abs(c.x) + CARD_L / 2 < G.LONG / 2 and abs(c.y - Y0) + CARD_W / 2 + 0.06 < G.WIDE / 2, "it lies in the tray"
    C.tla((-0.5, 2.05, 0), 1.24, facing=12, aim_r=(26, 14, 0), aim_l=(30, 14, 0), tail=-58)
    Y.tail_out(1, 1.4)
    S.box("crate", (0.98, 1.35, 0.17), (0.5, 0.42, 0.34), G.WOOD, bevel=0.012)
    C.mac((0.98, 1.33, 0.34), 0.5, facing=-28, aim_r=(66, 0, 0), aim_l=(58, 0, 0), mood="curious")
    print("mac hand", [round(v, 2) for v in G.world("mac-hand_r")], "card", [round(v, 2) for v in c])
    for o in bpy.data.objects:
        if o.name.startswith(("k-", "water", "tray", "pane", "shelf", "pot")):
            o.display.show_shadows = False
    return over


TOP_EDGE = G.TOP + 0.1

if __name__ == "__main__":
    S.W, S.H = 1200, 750
    os.makedirs(C.OUT, exist_ok=True)
    over = build()
    C.SKY = G.LIGHT
    bpy.context.scene.display.light_direction = Vector((0.25, 0.15, 0.95)).normalized()
    C.shot(NAME, (0.02, -2.75, 1.75), (0.02, 0.1, 0.72), 38)
    seen = {k: v["part_seen"] for k, v in exact.layers(C.OUT, NAME, ["water", "k-card", "k-diamond", "pane-water"], over, bare=over).items()}
    print(seen)
    gap = exact.apart(C.OUT, NAME)
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump({"cards": 1, "trays": 1, "cardLengthOverDepth": round(CARD_L / G.DEPTH, 1), "card": "lies level on the water", "partSeen": seen, "gapToTheFriends_px": gap, "size_px": [S.W, S.H]}, f, indent=1)
    print("ok:blockout", NAME)
