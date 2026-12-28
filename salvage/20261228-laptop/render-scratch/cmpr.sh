#!/bin/bash
# cmpr.sh TAG gpu|cpu OUTDIR
S=/tmp/claude-1000/s/615438550849/scratchpad; O=$S/cmp/$3; mkdir -p $O
G=(); [ $2 = gpu ] && G=(--device nvidia.com/gpu=all -e NVIDIA_DRIVER_CAPABILITIES=all)
B=(podman run --rm --network none "${G[@]}" --userns=keep-id --security-opt label=disable -e HOME=/tmp -e PYTHONDONTWRITEBYTECODE=1 -v $S/glq:/q:ro -v $HOME/claudia/lean-layouts:/repo:ro -v $O:/out -w /repo --entrypoint blender-python localhost/lnv-blender:$1)
"${B[@]}" /q/q.py 2>&1 | grep BPY | sed "s/^/$3 /"
s=$(date +%s); timeout 540 "${B[@]}" lean/art/tools/blockout_ns_square_blowup.py /out > $O.log 2>&1; echo "$3 rc=$? $(( $(date +%s)-s ))s $(tail -1 $O.log)"
