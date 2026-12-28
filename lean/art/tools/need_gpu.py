"""Stop at once when Blender would draw on the CPU. Import this after bpy, before any scene is built.

Pictures and films are rendered only on a computer with a graphics card (the operator's rule, 27 December 2026):
on the CPU they take too long to be useful. Without a card Blender does not fail. It draws in software and says nothing,
so every program that renders imports this file first.
"""
import sys

import gpu

gpu.init()
if gpu.platform.device_type_get() == "SOFTWARE":
    sys.exit(f"gpu_required: Blender found no graphics card here, only the software renderer {gpu.platform.renderer_get()}. "
             "Nothing was rendered. Use a computer with a graphics card, and give the container access to it "
             "(podman: --device nvidia.com/gpu=all, or --device /dev/dri).")
