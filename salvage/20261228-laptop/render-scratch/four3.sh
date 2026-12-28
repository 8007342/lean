# four.sh MODE theme... : renders the programs at once and makes one contact sheet
S=/tmp/claude-1000/s/615438550849/scratchpad; M=$1; shift; L=()
for t in "$@"; do u=${t//-/_}; (timeout 115 bash $S/blg.sh blockout_$u $M 2>&1 | grep -v "Saved\|EGL\|Vulkan" | grep "gap\|NOTE\|rror\|hand\|ok:" | cut -c1-600 | sed "s/^/$t: /") & L+=($S/out-gpu/blockout_$u/$t.png); done; wait
magick montage "${L[@]}" -resize 1000x -tile 2x -geometry +4+4 $S/view/four.png; echo "$SECONDS s"
