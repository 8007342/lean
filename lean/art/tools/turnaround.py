"""Turnaround of the reusable figures: front, three-quarter, side, back, one row each.

    python turnaround.py OUT_DIR [--size 1600x560]
Writes OUT_DIR/turnaround-<angle>.png (Workbench, material colours).
"""
import math
import os
import sys

import bpy

args = sys.argv[sys.argv.index("--") + 1:] if "--" in sys.argv else sys.argv[1:]
OUT = args[0]
W, H = (int(v) for v in (args[args.index("--size") + 1] if "--size" in args else "1600x560").split("x"))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import need_gpu  # noqa: E402,F401  (stops here on a computer without a graphics card)

bpy.ops.wm.read_factory_settings(use_empty=True)
import figures  # noqa: E402  (after the factory reset, which clears the data the module builds into)

scene = bpy.context.scene
figures.tlatoani(loc=(-0.45, 0, 0), height=1.2, pose={"arm_r": "reach"})
figures.macron(loc=(0.45, 0, 0), height=0.32 * 2.2, pose={"arm_r": "wave"}, mood="happy")   # shown 2.2x to read beside him

cam = bpy.data.objects.new("cam", bpy.data.cameras.new("cam"))
scene.collection.objects.link(cam)
scene.camera = cam
cam.data.lens = 38
scene.render.resolution_x, scene.render.resolution_y = W, H
scene.render.engine = "BLENDER_WORKBENCH"
scene.view_settings.view_transform = "Standard"
sh = scene.display.shading
sh.light, sh.color_type, sh.show_shadows, sh.show_cavity = "STUDIO", "MATERIAL", True, True
sh.background_type, sh.background_color = "VIEWPORT", (0.86, 0.9, 0.86)
scene.world = bpy.data.worlds.new("w")

for angle in (0, 35, 90, 180):
    a = math.radians(angle)
    d = 4.2
    cam.location = (d * math.sin(a), -d * math.cos(a), 0.75)
    cam.rotation_euler = (math.radians(88), 0, a)
    scene.render.filepath = f"{OUT}/turnaround-{angle:03d}.png"
    bpy.ops.render.render(write_still=True)
print("ok:turnaround", OUT)
