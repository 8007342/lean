#!/bin/bash
# four.sh OUT.png scene...  render and lay the pictures out two by two
T=$(cd "$(dirname "$0")" && pwd); o=$1; shift
O=${BLOCKOUT_OUT:-$HOME/.cache/tillandsias-project/blockouts}; mkdir -p "$O"
timeout "${BLOCKOUT_TIMEOUT:-1500}" $T/render.sh $O "$@" 2>&1 | grep -vE 'Saved|vulkan' | cut -c1-420
fs=(); for s in "$@"; do f=$O/$s/${s//_/-}.png; [ -f "$f" ] || { f=$O/gray.png; magick -size 1200x750 xc:gray $f; }; fs+=("$f"); done
magick montage "${fs[@]}" -tile 2x -geometry 950x+4+4 "$O/${o%.png}.jpg"
