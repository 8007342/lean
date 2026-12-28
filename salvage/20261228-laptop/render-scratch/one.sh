#!/bin/bash
S=/tmp/claude-1000/s/615438550849/scratchpad; n=ns_${1//-/_}
timeout 280 bash $S/blg.sh blockout_$n > $S/base/$1.log 2>&1
echo "$1: $(grep -hE '^gaps|Error|Killed' $S/base/$1.log | tail -2 | tr '\n' ' ' | cut -c1-240)"
