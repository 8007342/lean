#!/bin/bash
# recs.sh scene...: rerun nothing; writes webp files and records of ns- scenes, then checks them and shows sizes
set -e
S=/tmp/claude-1000/s/615438550849/scratchpad; cd ~/claudia/lean-layouts; K=()
for s in "$@"; do ln -sfn $S/out-gpu/blockout_ns_${s//-/_} $S/ns-out/ns_${s//-/_}; t=${s%-scene-*}; K+=("ns-$t/scene-${s##*-}"); done
LD_LIBRARY_PATH=$S/luab $S/luab/lua lean/art/tools/render/records.lua $S/ns-out "${K[@]}"
for k in "${K[@]}"; do python3 -I - "$k" <<'P'
import json,hashlib,sys,os
k=sys.argv[1]; d=json.load(open(f'lean/art/{k}/record.json')); h=lambda p: hashlib.sha256(open(p,'rb').read()).hexdigest()
for v in d['blockout']['files'].values(): assert h(v['file'])==v['sha256'] and os.path.getsize(v['file'])<=350*1024,v
assert h(d['blockout']['script'])==d['blockout']['sha256']; g=d['counts']['gapToTheFriends_px']; assert min(g.values())>=40
p=d['steps'][0]['prompt']; print(k,g,'KB',[os.path.getsize(v['file'])//1024 for v in d['blockout']['files'].values()],'tail:',[x for x in ('left','right') if f'it is on the {x} side' in p], 'hidden' if 'almost hidden' in p else '')
P
D=lean/art/$k; magick $D/layout-bare.webp $D/overlay.webp -composite /tmp/claude-1000/s/615438550849/scratchpad/c.png; echo "  overlay on bare vs layout: $(magick compare -metric MAE $D/layout.webp $S/c.png null: 2>&1 || true)"; done
