#!/bin/bash
# publish.sh "commit subject" theme... : records, checks, commit, merge, push, check on the remote. REVIEW.md must already have the report.
set -euo pipefail
T=$(cd "$(dirname "$0")" && pwd); cd "$(git -C "$(dirname "$0")" rev-parse --show-toplevel)"; msg=$1; shift
O=${BLOCKOUT_OUT:-$HOME/.cache/tillandsias-project/blockouts}; mkdir -p "$O"
lua "$T/records.lua" "$O" "$@"
cat > "$O/check.py" <<'P'
import json,hashlib,subprocess,sys,os
ref=sys.argv[1]
g=(lambda p: open(p,'rb').read()) if ref=='-' else (lambda p: subprocess.run(['git','show',ref+':'+p],check=True,capture_output=True).stdout)
for t in sys.argv[2:]:
    d=json.loads(g(f'lean/art/{t if "/" in t else t+"/hero"}/record.json')); f=d['blockout']['files']
    assert 'layout' in f and (d['overlay'] is None or {'layout-bare','overlay','mask'}<=set(f)),t
    for v in f.values():
        b=g(v['file']); assert hashlib.sha256(b).hexdigest()==v['sha256'],v['file']; assert len(b)<=360000,v['file']
    assert hashlib.sha256(g(d['blockout']['script'])).hexdigest()==d['blockout']['sha256'],t
    print(ref,t,'ok',sorted(f))
P
python3 -I "$O/check.py" - "$@"
for t in "$@"; do d=$t; [[ $t == */* ]] || d=$t/hero; s=${t//-/_}; git add "lean/art/$d" "lean/art/tools/blockout_${s//\//_}.py"; done
git add lean/art/REVIEW.md lean/art/tools/render/records.lua
git commit -q -m "$msg" -m "Block-outs, not painted." -m "Co-Authored-By: Claude Opus 5.6 <noreply@anthropic.com>
Claude-Session: https://claude.ai/code/session_01ALj27Qg7FPK78WehN6Xhft"
git fetch -q; git merge --no-edit origin/work/4268-rend 2>&1 | tail -1
git push -q 2>&1 | grep -v trace: || true
git fetch -q; [ "$(git rev-parse HEAD)" = "$(git rev-parse origin/work/4268-rend)" ]
python3 -I "$O/check.py" origin/work/4268-rend "$@"
git status -s; git log --oneline -1
