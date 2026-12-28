#!/bin/bash
# render.sh OUT scene... : block-outs side by side
O=$1; shift; cd "$(git -C "$(dirname "$0")" rev-parse --show-toplevel)"; export PYTHONDONTWRITEBYTECODE=1
for s in "$@"; do ( $HOME/.cache/tillandsias-project/bpy/venv2/bin/python lean/art/tools/blockout_$s.py $O/$s > $O/$s.log 2>&1; echo "$s exit $?" ) & done; wait
for s in "$@"; do echo "== $s"; tail -n 6 $O/$s.log | cut -c1-700; done
