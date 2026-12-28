#!/bin/bash
# render.sh OUT scene... : block-outs, BLOCKOUT_JOBS (3) at a time, on the graphics card (blender-python; the old venv does not get the card)
O=$1; shift; cd "$(git -C "$(dirname "$0")" rev-parse --show-toplevel)"; export PYTHONDONTWRITEBYTECODE=1
export O; printf '%s\n' "$@" | xargs -P "${BLOCKOUT_JOBS:-3}" -I{} bash -c 'blender-python lean/art/tools/blockout_{}.py $O/{} > $O/{}.log 2>&1 < /dev/null; echo "{} exit $?"' 
for s in "$@"; do echo "== $s"; tail -n 6 $O/$s.log | cut -c1-700; done
