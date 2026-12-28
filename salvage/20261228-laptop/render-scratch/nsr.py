import sys, runpy, os
sys.path.insert(0,"/repo/lean/art/tools"); f="blockout_ns_comes_to_rest_scene_1.py"; sys.argv=[f,"/out"]
import bpy, exact, numpy as np
def layers(out,name,things,over,bare=(),frames=(),arms=()):
    m=exact._flat(out+"/t.png",{t:(1,1,1) for t in over},"32")[...,:1]>0.02
    P=exact._rim(m[...,0])
    for w in ("tla","mac"):
        ns={o.name:(1,1,1) for o in bpy.data.objects if o.type=="MESH" and o.name.startswith(w+"-")}
        Q=exact._rim(exact._flat(out+"/t.png",ns,"OFF")[...,0]>0.5)
        print("GAP",w,len(ns),len(Q),round(min(float(np.sqrt(((P[i:i+500,None]-Q[None])**2).sum(2).min())) for i in range(0,len(P),500))) if len(Q) else None)
    sys.stdout.flush(); os._exit(0)
exact.layers=layers
runpy.run_path("/repo/lean/art/tools/"+f,run_name="__main__")
