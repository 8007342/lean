import json,os,random,sys
C=os.path.expanduser("~/.cache/tillandsias-project/"); O=os.path.join(sys.argv[1],"")
lf=[json.loads(l) for l in open(C+"models/lean-finder/mathlib4_28_0.jsonl")]
names={x["name"] for x in lf}; ours={l.split("\t")[0] for l in open(C+"lemma-index/records.tsv")}
both=names&ours
qs=[]
for l in open(C+"lean/lake/lean__lean/tmp-qr.tsv"):
    a=l.rstrip("\n").split("\t")
    if a[1] in both: qs.append(["qr",a[1],[a[1]],a[2]])
n=0
for l in open(os.path.join(os.path.dirname(os.path.abspath(__file__)),"../lemma-finder/eval.tsv")):
    a=l.rstrip("\n").split("\t")
    if l[0]=="#" or len(a)<2 or a[1]=="-": continue
    g=[x for x in a[1].split("|") if x in both]
    if g: qs.append(["own",g[0],g,a[0]]); n+=1
json.dump(qs,open(O+"qs.json","w"))
P="You are an expert in Lean, now please find a lean statement corresponding to this description: "
json.dump([P+q[3] for q in qs],open(O+"lf_q.json","w"))
random.seed(1); ix=random.sample(range(len(lf)),24)
g=lambda o,k:str(o.get(k))
json.dump(ix,open(O+"chk_ix.json","w"))
json.dump(["{'formal_name': '"+g(lf[i],"name")+"', 'kind': '"+g(lf[i],"kind")+"', 'type': '"+g(lf[i],"typeFull")+"', 'docstring': '"+g(lf[i],"docString")+"'}" for i in ix],open(O+"chk.json","w"))
print(len(qs)-n,"MathlibQR +",n,"own; theorems",len({q[1] for q in qs}), "both", len(both))
