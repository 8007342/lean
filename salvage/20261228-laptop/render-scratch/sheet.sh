#!/bin/bash
# sheet.sh OUT scene... : contact sheet of the last layouts
S=/tmp/claude-1000/s/615438550849/scratchpad; o=$1; shift; L=()
for s in "$@"; do L+=("$S/out-gpu/blockout_ns_${s//-/_}/ns-$s.png"); done
magick montage "${L[@]}" -resize 960x -tile 2x -geometry +4+4 $S/view/$o.png
