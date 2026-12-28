import bpy, numpy as np, sys
bad=0
for n in ("kings-scene-1.png","kings-scene-1-bare.png"):
    a,b=(np.array(bpy.data.images.load(f"/s/{d}/{n}",check_existing=False).pixels[:]) for d in ("ng-new","ng-base"))
    k=int((a!=b).sum()); bad+=k; print(n,a.size,"values, different:",k)
sys.exit(bool(bad))
