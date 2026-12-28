"""What the heroes, the stations and the scenes have in common: the camera, the draft, the exact layers, the counts and the limits.

    import hero
    hero.run(NAME, build, cam=(loc, target, lens), light=(x, y, z))

`build()` draws the scene and returns a dict: `every` (names that are measured), `over` and `bare` (as in exact.layers, `every` if left out),
`held` lists the arms that hold a thing of the layer, as (side, prefix): they go into the layer and out of the bare render, so that a painter does
not add a third arm. A hand that touches a thing of the layer and is not in `held` is printed.
They are for hands that the mathematics needs. A thing that can lie, lean or hang needs no hand.
`gap` is the smallest distance in pixels between the layer and both friends (checked; 40 for a scene without an arm in the layer).
`frames`, `out` (what goes to counts.json) and `least` ({name: smallest part that must be seen}; 0.6 for the others).
"""
import json
import os
import sys

import bpy
from bpy_extras.object_utils import world_to_camera_view
from mathutils import Vector

import blockout_classics as C
import courtyard as Y
import exact
import scene as S


SCENE = (1200, 750)


def on_picture(p):
    """Where a point is in the picture, from (0, 0) below on the left to (1, 1). Only after the shot."""
    q = world_to_camera_view(bpy.context.scene, bpy.context.scene.camera, Vector(p))
    return q.x, q.y


def touching(over):
    """The hands that are at a thing of the layer: (side, prefix, thing)."""
    got = []
    for prefix, side, hand, r in (("tla", -1, "tla-hand-1", 0.075), ("tla", 1, "tla-hand1", 0.075), ("mac", -1, "mac-hand_r", 0.04), ("mac", 1, "mac-hand_l", 0.04)):
        if hand not in bpy.data.objects:
            continue
        p = Y.world(hand)
        for n in over:
            o = bpy.data.objects[n]
            if n.startswith(("tla-", "mac-")) or o.type != "MESH":
                continue
            ok, q, _, _ = o.closest_point_on_mesh(o.matrix_world.inverted() @ p)
            if ok and (o.matrix_world @ q - p).length < r:
                got.append((side, prefix, n))
                break
    return got


def run(name, build, cam, light, after=None, size=(1600, 1000)):
    S.W, S.H = size                                         # a hero or a station; a scene is SCENE
    os.makedirs(C.OUT, exist_ok=True)
    got = build()
    held = got.get("held", [])
    C.HELD = {n: (side, prefix) for side, prefix in held for n in Y.arm(side, prefix)}
    bpy.context.scene.display.light_direction = Vector(light).normalized()
    C.shot(name, *cam)
    if after:
        got["out"].update(after())
    if "--draft" in sys.argv:
        sys.exit(0)
    every = got["every"]
    over, bare = list(got.get("over", every)), list(got.get("bare", every))
    free = [t for t in touching(over) if t[:2] not in held]
    left = [n for n in over if n not in bare]
    if left:
        print("NOTE: in the layer and also in the bare layout, so a painter may draw it a second time:", left)
    if free:
        print("NOTE: a hand at a thing of the layer, and not in held:", free)
    arms = [n for n in C.HELD if n in bpy.data.objects]     # some parts are joined now
    assert len({C.HELD[n] for n in arms}) == len(held), "every held arm is in the layer"
    seen = exact.layers(C.OUT, name, every, over + arms, bare + arms, got.get("frames", ()), arms)
    if "gap" in got:                                        # a painter never draws a friend exactly where the layout has it
        got["out"]["gapToTheFriends_px"] = near = exact.gaps(C.OUT, name)
        print("gap", near)
        assert min(near.values()) >= got["gap"], "the layer is too near to a friend"
    out = {"size_px": [S.W, S.H], **got["out"], "seen": {n: seen[n]["part_seen"] for n in every}, "centre_px": {n: seen[n]["centre_px"] for n in every}}
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump(out, f, indent=1)
    least = got.get("least", {})
    print({n: v for n, v in out["seen"].items() if v < 0.9})
    bad = {n: v for n, v in out["seen"].items() if v < least.get(n, 0.6)}
    assert not bad, bad
    print("ok:blockout", name)
