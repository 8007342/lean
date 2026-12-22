"""Lean Finder against the search of today, on theorems that both indexes have. See plan/mathlib-access.md, trial 5.

    python -I prepare.py <folder>; python -I qwen3_embed.py <model> <folder>/lf_q.json <folder>/lf_q.npy; python -I compare.py <folder>
"""
import json,os,sys,urllib.request
import numpy as np
C=os.path.expanduser("~/.cache/tillandsias-project/"); O=os.path.join(sys.argv[1],"")
qs=json.load(open(O+"qs.json")); D=C+"models/lean-finder/"
lfn=[json.loads(l)["name"] for l in open(D+"mathlib4_28_0.jsonl")]
our=[l.split("\t")[0] for l in open(C+"lemma-index/records.tsv")][1:]
li={n:i for i,n in enumerate(lfn)}; oi={n:i for i,n in enumerate(our)}
both=sorted(li.keys()&oi.keys()); pos={n:i for i,n in enumerate(both)}
L=np.memmap(D+"mathlib4_28_0.index",np.float32,"r",45,(len(lfn),4096)); lsel=np.array([li[n] for n in both])
V=np.fromfile(C+"lemma-index/vectors.i8",np.int8).reshape(-1,512); assert len(V)==len(our)
V=V[[oi[n] for n in both]].astype(np.float32); V/=np.linalg.norm(V,axis=1,keepdims=True)
f=O+"q4.npy"
if not os.path.exists(f):
    I="Instruct: Given a question about mathematics, retrieve the Lean theorem that states it\nQuery: "; o=[]
    for i in range(0,len(qs),64):
        r=urllib.request.Request("http://inference:13305/api/v1/embeddings",json.dumps({"model":"Qwen3-Embedding-4B-GGUF","input":[I+q[3] for q in qs[i:i+64]]}).encode(),{"content-type":"application/json"})
        d=json.load(urllib.request.urlopen(r))["data"]; o+=[x["embedding"] for x in sorted(d,key=lambda x:x["index"])]
    np.save(f,np.array(o,np.float32))
Q=np.load(f)[:,:512]; Q/=np.linalg.norm(Q,axis=1,keepdims=True)
K=200
def top(S):
    t=np.argpartition(-S,K,1)[:,:K]; return np.take_along_axis(t,np.argsort(-np.take_along_axis(S,t,1),1),1)
T={"4B, 512 numbers (today)":top(Q@V.T)}
if os.path.exists(O+"lf_q.npy"):
    A=np.load(O+"lf_q.npy"); s=np.empty((len(qs),len(both)),np.float32)
    s8=np.empty_like(s)
    for a in range(0,len(both),20000):
        X=np.array(L[lsel[a:a+20000]]); s[:,a:a+20000]=A@X.T
        Y=X[:,:1024]; Y=np.round(Y/np.linalg.norm(Y,axis=1,keepdims=True)*400).clip(-127,127); s8[:,a:a+20000]=(A[:,:1024]@Y.T)/np.linalg.norm(Y,axis=1)
    T["Lean Finder, all 4096"]=top(s); T["Lean Finder, first 1024 int8"]=top(s8)
    a,b=T["4B, 512 numbers (today)"],T["Lean Finder, all 4096"]; F=[]
    for x,y in zip(a,b):
        r={}
        for t in (x,y):
            for p,i in enumerate(t): r[i]=r.get(i,0)+1/(60+p+1)
        F.append(sorted(r,key=lambda i:-r[i])[:K])
    T["both, fused by rank"]=np.array(F)
gold=[{pos[g] for g in q[2]} for q in qs]
R={n:np.array([next((p+1 for p,i in enumerate(t) if i in g),999) for t,g in zip(T_,gold)]) for n,T_ in T.items()}
kind=np.array([q[0] for q in qs]); grp=np.array([q[1] for q in qs])
base=R["4B, 512 numbers (today)"]; rng=np.random.default_rng(1)
for k in ("qr","own"):
    m=kind==k; print(f"\n{k}: {m.sum()} questions, {len(set(grp[m]))} theorems, {len(both)} candidates")
    gs=[np.where(m&(grp==g))[0] for g in sorted(set(grp[m]))]
    for n,r in R.items():
        c=lambda x:100*(r[m]<=x).mean(); d=(r<=10).astype(float)-(base<=10)
        bs=[]
        for _ in range(3000):
            j=np.concatenate([gs[i] for i in rng.integers(0,len(gs),len(gs))]); bs.append(100*d[j].mean())
        print(f"  {n:32} first {c(1):5.1f}  top10 {c(10):5.1f}  top50 {c(50):5.1f}  top10 against today {100*d[m].mean():+5.1f} ({np.percentile(bs,2.5):+.1f} to {np.percentile(bs,97.5):+.1f})")
    if len(R)>1: print("  in the top 50 of either: %.1f"%(100*((np.minimum(base,R["Lean Finder, all 4096"])[m])<=50).mean()))
print("\nqr, the same interval for first place and for the top 50 of either")
m=kind=="qr"; gs=[np.where(m&(grp==g))[0] for g in sorted(set(grp[m]))]; lf=R["Lean Finder, all 4096"]
for n,d in (("first, Lean Finder",(lf==1)*1.-(base==1)),("top 50 of either",(np.minimum(lf,base)<=50)*1.-(base<=50))):
    bs=[100*d[np.concatenate([gs[i] for i in rng.integers(0,len(gs),len(gs))])].mean() for _ in range(3000)]
    print(f"  {n:22} {100*d[m].mean():+.1f} ({np.percentile(bs,2.5):+.1f} to {np.percentile(bs,97.5):+.1f})")
