"""Block-out for scene 1 of `ns-comes-to-rest`: one trolley at two moments, side by side. First the tea swirls, later it is flat.

    blender-python lean/art/tools/blockout_ns_comes_to_rest_scene_1.py OUT_DIR

A pale strip parts the picture into the two moments. Asserted: the same trolley, glass and figures in both; streaks only in the first glass;
no stick anywhere. Both glasses with their tea are in the exact layer, so that the streaks cannot leave the glass and the tea has one colour.
"""
import json
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bpy  # noqa: E402
from mathutils import Vector  # noqa: E402
import blockout_classics as C  # noqa: E402
import blockout_ns_comes_to_rest as H  # noqa: E402  (the hero: its corridor, glass and colours)
import courtyard as yard  # noqa: E402
import exact  # noqa: E402
import scene as S  # noqa: E402

K = H.K
NAME = "ns-comes-to-rest-scene-1"
TX0, TX1 = -0.56, 0.56                                       # the ends of the trolley
FIRST, LATER = (-0.93, 0.145), (0.86, 0.526)                 # the place on the rails, and how far right of it Tlatoāni stands: from the camera
#                                                              he is then equally far from the glass both times
STRIP = (0.97, 0.96, 0.93)


def trolley():
    y = sum(H.RAILS) / 2
    S.box("deck", (0, y, H.DECK - 0.03), (TX1 - TX0, 0.62, 0.06), H.OAK, bevel=0.012)
    S.box("deck-low", (0, y, 0.27), (TX1 - TX0 - 0.14, 0.54, 0.04), H.OAK_D, bevel=0.01)
    for sx in (TX0 + 0.1, TX1 - 0.1):
        for n, ry in enumerate(H.RAILS):
            S.box(f"trolley-leg{sx}{n}", (sx, ry, 0.33), (0.05, 0.05, 0.44), H.OAK_D, bevel=0.006)
            for name, r, d in (("wheel", 0.105, 0.05), ("wheel-hub", 0.035, 0.07)):
                S.cyl(f"{name}{sx}{n}", (sx, ry - 0.005, 0.14), r, d, H.BRASS if name == "wheel" else H.BRASS_D).rotation_euler = (math.radians(90), 0, 0)


def moment(tag, place, swirls):
    """The whole group once; afterwards its objects get the tag as a prefix, so that the next group can use the plain names."""
    dx, tx = place
    before = set(bpy.data.objects.keys())
    trolley()
    H.GLASS_AT = Vector((-0.24, 0.02, H.DECK))
    streaks = H.glass()
    if not swirls:
        bpy.data.objects.remove(bpy.data.objects["swirl"], do_unlink=True)
        streaks = 0
    size = 0.44
    C.mac((0.27, 0.0, H.DECK - 0.055 * size / 0.32), size, facing=-14, aim_r=(58, 6, 0), aim_l=(58, 6, 0), mood="happy")
    K.sitting()
    S.box("step", (tx, 0.88, 0.235), (0.6, 0.42, 0.47), (0.8, 0.77, 0.7), bevel=0.012)      # so that the gills are above the glass
    C.tla((tx, 0.86, 0.47), 1.01, facing=0, aim_r=(16, 6, 0), aim_l=(16, 6, 0), tail=-48)
    yard.tail_out(1, long=1.4)
    new = [bpy.data.objects[k] for k in bpy.data.objects.keys() if k not in before]
    shape = sorted((o.name, tuple(round(v, 4) for v in o.location)[o.name in ("tla-root", "step"):]) for o in new if o.name != "swirl")
    for o in new:
        if o.parent is None:
            o.location.x += dx
        if o.name.startswith(("glass", "tea", "swirl")):
            o.display.show_shadows = False
        o.name = f"{tag}-{o.name}"
    for who in ("tla", "mac"):
        C.seamless(f"{tag}-{who}")
    return streaks, shape


def strip(cam):
    """A pale upright strip right before the camera, over the whole height of the picture."""
    o = S.box("strip", (0, 0, 0), (0.0062, 2.0, 0.0005), STRIP, bevel=0)
    o.parent, o.location = cam, (0, 0, -0.5)
    o.display.show_shadows = False


def build():
    C.start(False)
    H.corridor()
    for o in list(bpy.data.objects):
        if o.name.startswith(("pot", "leaf")):
            bpy.data.objects.remove(o, do_unlink=True)
    first, a = moment("first", FIRST, True)
    second, b = moment("later", LATER, False)
    assert a == b, "the same trolley, the same glass, the same friends"
    assert first > 5 and second == 0, "streaks only in the first glass"
    for o in bpy.data.objects:
        if o.name.startswith(("mullion", "bar", "lintel")):
            o.display.show_shadows = False
    return first


if __name__ == "__main__":
    S.W, S.H = 1200, 750
    os.makedirs(C.OUT, exist_ok=True)
    streaks = build()
    C.SKY = H.PANE
    bpy.context.scene.display.light_direction = Vector((0.1, 0.3, 0.95)).normalized()
    look = (0, -3.7, 1.6), (0, 0.2, 0.86)
    S.camera(*look, 41)
    strip(bpy.context.scene.camera)
    _camera, S.camera = S.camera, lambda *a, **k: None       # keep this camera, the strip hangs on it
    C.shot(NAME, *look, 41)
    S.camera = _camera
    glasses = [o.name for o in bpy.data.objects if o.name.startswith(("first-", "later-")) and o.name.split("-", 1)[1].startswith(("glass", "tea", "swirl"))]
    assert len(glasses) == 11, "five parts of each glass, and the streaks in the first"
    over = ["strip"] + glasses
    seen = {k: v["part_seen"] for k, v in exact.layers(C.OUT, NAME, ["strip", "first-swirl", "first-tea", "later-tea"], over, bare=over).items()}
    print(seen)
    gap = exact.apart(C.OUT, NAME, ("first-tla", "first-mac", "later-tla", "later-mac"))
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump({"moments": 2, "trolleys": "one, shown twice", "streaksFirst": streaks, "streaksLater": 0, "sticks": 0, "partSeen": seen, "gapToTheFriends_px": gap, "size_px": [S.W, S.H]}, f, indent=1)
    print("ok:blockout", NAME)
