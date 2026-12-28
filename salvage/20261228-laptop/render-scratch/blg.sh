#!/bin/bash
# bl.sh <script-name> [args]: run a block-out in the Blender image
S=/tmp/claude-1000/s/615438550849/scratchpad; O=$S/out-gpu/$1; mkdir -p $O
podman run --rm --network none --device nvidia.com/gpu=all -e NVIDIA_DRIVER_CAPABILITIES=all --userns=keep-id --security-opt label=disable -e HOME=/tmp -e PYTHONDONTWRITEBYTECODE=1 \
  -v $HOME/claudia/lean-layouts:/repo:ro -v $O:/out -w /repo --entrypoint blender-python localhost/lnv-blender:layouts lean/art/tools/$1.py /out "${@:2}" 2>&1 | grep -v "^Fra:\|^Saved\|^ Time" | tail -n 25
