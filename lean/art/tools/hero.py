"""What the heroes, the stations and the scenes have in common: the camera, the draft, the exact layers, the counts and the limits.

    import hero
    hero.run(NAME, build, cam=(loc, target, lens), light=(x, y, z))

`build()` draws the scene and returns a dict: `every` (names that are measured), `over` and `bare` (as in exact.layers, `every` if left out),
`frames`, `out` (what goes to counts.json) and `least` ({name: smallest part that must be seen}; 0.6 for the others).
"""
import json
import os
import sys

import bpy
from bpy_extras.object_utils import world_to_camera_view
from mathutils import Vector

import blockout_classics as C
import exact
import scene as S


SCENE = (1200, 750)


def on_picture(p):
    """Where a point is in the picture, from (0, 0) below on the left to (1, 1). Only after the shot."""
    q = world_to_camera_view(bpy.context.scene, bpy.context.scene.camera, Vector(p))
    return q.x, q.y


def run(name, build, cam, light, after=None, size=(1600, 1000)):
    S.W, S.H = size                                         # a hero or a station; a scene is SCENE
    os.makedirs(C.OUT, exist_ok=True)
    got = build()
    bpy.context.scene.display.light_direction = Vector(light).normalized()
    C.shot(name, *cam)
    if after:
        got["out"].update(after())
    if "--draft" in sys.argv:
        sys.exit(0)
    every = got["every"]
    seen = exact.layers(C.OUT, name, every, got.get("over", every), got.get("bare", every), got.get("frames", ()))
    out = {"size_px": [S.W, S.H], **got["out"], "seen": {n: seen[n]["part_seen"] for n in every}, "centre_px": {n: seen[n]["centre_px"] for n in every}}
    with open(os.path.join(C.OUT, "counts.json"), "w") as f:
        json.dump(out, f, indent=1)
    least = got.get("least", {})
    print({n: v for n, v in out["seen"].items() if v < 0.9})
    bad = {n: v for n, v in out["seen"].items() if v < least.get(n, 0.6)}
    assert not bad, bad
    print("ok:blockout", name)
