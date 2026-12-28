import os,re
P=os.path.expanduser('~/claudia/lean-layouts/lean/art/tools/render/records.lua')
def rl(key,*prs):
    t=open(P).read(); th,it=key.rsplit('-scene-',1)
    i=t.index(f'theme = "ns-{th}", item = "scene-{it}"'); j=t.find('{ theme =',i+5); j=j if j>0 else t.index('\n}\n',i); b=t[i:j]
    for a,c in prs:
        assert b.count(a)==1,(key,b.count(a),a); b=b.replace(a,c)
    open(P,'w').write(t[:i]+b+t[j:])
