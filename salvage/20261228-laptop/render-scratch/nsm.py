import sys, runpy, os
sys.path.insert(0,"/repo/lean/art/tools"); f=sys.argv[1]; sys.argv=[f,"/out"]
import exact, numpy as np
def layers(out,name,things,over,bare=(),frames=(),arms=()):
    m=exact._flat(os.path.join(out,name+"-t.png"),{t:(1,1,1) for t in over},"32")[...,:1]
    exact._save(os.path.join(out,name+"-mask.png"),np.concatenate([m,m,m,np.ones_like(m)],2))
    print("GAP",exact.gaps(out,name),"IN-BARE",[t for t in over if t not in bare]); sys.stdout.flush(); os._exit(0)
exact.layers=layers
runpy.run_path(f"/repo/lean/art/tools/{f}",run_name="__main__")
