import bpy, gpu
for e in (0,1):
    try: print("R", gpu.platform.renderer_get(), "|", gpu.platform.vendor_get(), "|", gpu.platform.device_type_get(), "|", gpu.platform.backend_type_get())
    except Exception as x: print("E", repr(x))
    if e==0:
        try: gpu.init(); print("init ok")
        except Exception as x: print("init", repr(x))
