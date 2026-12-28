#!/bin/bash
# pack.sh <theme> [item]: PNGs of the last run -> lean/art/<theme>/<item> as webp
set -e
I=${2:-hero}; T=$1; [ $I = hero ] || T=$1-$I
N=blockout_${T//-/_}; O=/tmp/claude-1000/s/615438550849/scratchpad/out-gpu/$N; D=$HOME/claudia/lean-layouts/lean/art/$1/$I; mkdir -p $D
magick $O/$T.png -quality 88 $D/layout.webp
magick $O/$T-bare.png -quality 88 $D/layout-bare.webp
magick $O/$T-mask.png -define webp:lossless=true $D/mask.webp
magick $O/$T-overlay.png -define webp:lossless=false -quality 92 -define webp:alpha-quality=100 $D/overlay.webp
magick $D/layout-bare.webp $D/overlay.webp -composite $O/comp.png; echo "$T overlay on bare vs layout: $(magick compare -metric MAE $D/layout.webp $O/comp.png null: 2>&1)"
