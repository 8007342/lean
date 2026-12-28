import re,sys,os
D=os.path.expanduser('~/claudia/lean-layouts/lean/art/tools/')
def ed(s,*prs,tail=None):
    p=D+'blockout_ns_'+s.replace('-','_')+'.py'; t=open(p).read()
    for a,b in prs:
        assert t.count(a)==1,(s,t.count(a),a); t=t.replace(a,b)
    if tail:
        if 'import courtyard as Y' not in t: t=t.replace('import exact  # noqa: E402\n','import courtyard as Y  # noqa: E402\nimport exact  # noqa: E402\n',1)
        t=re.sub(r'\n    Y\.tail_out\([^\n]*','',t)
        m=re.search(r'\n    C\.tla\([^\n]*',t); t=t[:m.end()]+f'\n    Y.tail_out({tail})'+t[m.end():]
    open(p,'w').write(t)
